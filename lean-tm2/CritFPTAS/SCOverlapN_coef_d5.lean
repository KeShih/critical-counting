import CritFPTAS.SCOverlapDefs
import CritFPTAS.SCOverlapAsm
import CritFPTAS.SCHeatFinal
import CritFPTAS.SCHeatN_h4a
import CritFPTAS.SCAngSSM
import CritFPTAS.sccutspreN_cut_markov
import CritFPTAS.SCCutsPreAsm
import CritFPTAS.SCCutsPreN_p4_charge
import CritFPTAS.sccutspreN_p4_fail

/-!
# SC-OVERLAP node `N.coef_d5`: shell bounds and defect rates (`overlap.md:88–97`, `C3-overlap.md` Lemma C/D/Cor T/(D5))

Frozen sub-node of `[COEF]` (agy repair 2026-12-25). Inputs: `SCCutsPre.P4Stmt`, `P6Stmt`, `P7Stmt`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCOverlap

namespace CoefD5Aux

open CritFPTAS CritFPTAS.SCBatches CritFPTAS.SCHeat CritFPTAS.SCAng CritFPTAS.SCRP

/-! ## Section 1: Analytic, angle-contraction, and `parOcc` Lipschitz helpers -/

/-- Critical occupancy ceiling `β_c = λ_c / (1 + λ_c)` (`C3-overlap.md` §2). -/
def betaC (d : ℕ) : ℝ := lamc d / (1 + lamc d)

/-- Single-coordinate angular contraction factor `ρ_c = √β_c < 1` (`C3-overlap.md` §3). -/
def rhoC (d : ℕ) : ℝ := Real.sqrt (betaC d)

lemma betaC_pos {d : ℕ} (hd : 2 ≤ d) : 0 < betaC d := by
  unfold betaC; have := lamc_pos hd; positivity

lemma betaC_lt_one {d : ℕ} (hd : 2 ≤ d) : betaC d < 1 := by
  unfold betaC; have := lamc_pos hd; rw [div_lt_one (by linarith)]; linarith

lemma rhoC_pos {d : ℕ} (hd : 2 ≤ d) : 0 < rhoC d :=
  Real.sqrt_pos.2 (betaC_pos hd)

lemma rhoC_lt_one {d : ℕ} (hd : 2 ≤ d) : rhoC d < 1 := by
  unfold rhoC
  calc Real.sqrt (betaC d) < Real.sqrt 1 := Real.sqrt_lt_sqrt (betaC_pos hd).le (betaC_lt_one hd)
    _ = 1 := Real.sqrt_one

lemma lamc_mul_one_sub_inv_pow {d : ℕ} (hd : 2 ≤ d) :
    lamc d * (1 - (d : ℝ)⁻¹) ^ d = 1 / ((d : ℝ) - 1) := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have hq : 1 - (d : ℝ)⁻¹ = qd d := by unfold qd; field_simp
  rw [hq]; exact lamc_mul_qd_pow hd

lemma parOcc_crit_fixed {d : ℕ} (hd : 2 ≤ d) :
    lamc d * (1 - (d : ℝ)⁻¹) ^ d / (1 + lamc d * (1 - (d : ℝ)⁻¹) ^ d) = (d : ℝ)⁻¹ := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hd0 : (d : ℝ) ≠ 0 := by linarith
  have hdm1 : (d : ℝ) - 1 ≠ 0 := by linarith
  rw [lamc_mul_one_sub_inv_pow hd]
  field_simp [hd0, hdm1]
  ring

/-- Telescoping product perturbation bound (`|∏ f - ∏ g| ≤ |S| * B^(|S|-1) * ε`). -/
lemma prod_sub_prod_le {α : Type*} [DecidableEq α] (S : Finset α) (f g : α → ℝ) {B ε : ℝ}
    (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hf : ∀ x ∈ S, |f x| ≤ B) (hg : ∀ x ∈ S, |g x| ≤ B) (hd : ∀ x ∈ S, |f x - g x| ≤ ε) :
    |∏ x ∈ S, f x - ∏ x ∈ S, g x| ≤ (S.card : ℝ) * B ^ (S.card - 1) * ε := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hfa := hf a (Finset.mem_insert_self a S)
    have hda := hd a (Finset.mem_insert_self a S)
    have hS := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
      (fun x hx => hg x (Finset.mem_insert_of_mem hx))
      (fun x hx => hd x (Finset.mem_insert_of_mem hx))
    have hprod_g : |∏ x ∈ S, g x| ≤ B ^ S.card := by
      rw [Finset.abs_prod]
      calc ∏ x ∈ S, |g x| ≤ ∏ _x ∈ S, B :=
            Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
              (fun x hx => hg x (Finset.mem_insert_of_mem hx))
        _ = B ^ S.card := by simp
    have hsplit : f a * ∏ x ∈ S, f x - g a * ∏ x ∈ S, g x =
        (f a - g a) * ∏ x ∈ S, g x + f a * (∏ x ∈ S, f x - ∏ x ∈ S, g x) := by ring
    rw [hsplit]
    calc |(f a - g a) * ∏ x ∈ S, g x + f a * (∏ x ∈ S, f x - ∏ x ∈ S, g x)|
        ≤ |(f a - g a) * ∏ x ∈ S, g x| + |f a * (∏ x ∈ S, f x - ∏ x ∈ S, g x)| := abs_add_le _ _
      _ = |f a - g a| * |∏ x ∈ S, g x| + |f a| * |∏ x ∈ S, f x - ∏ x ∈ S, g x| := by
          rw [abs_mul, abs_mul]
      _ ≤ ε * B ^ S.card + B * ((S.card : ℝ) * B ^ (S.card - 1) * ε) := by gcongr
      _ ≤ ((S.card + 1 : ℕ) : ℝ) * B ^ (S.card + 1 - 1) * ε := by
          cases hSc : S.card with
          | zero => simp
          | succ m =>
            have hsub : m + 1 - 1 = m := by omega
            have hEq : ε * B ^ (m + 1) + B * (((m + 1 : ℕ) : ℝ) * B ^ m * ε) =
                (((m + 1) + 1 : ℕ) : ℝ) * B ^ ((m + 1) + 1 - 1) * ε := by
              simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
              rw [pow_succ']; ring
            rw [hsub, hEq]

/-- Lemma C (`C3-overlap.md` §2): `parOcc (lamc d)` is `(d * lamc d)`-Lipschitz at `(1/d, ..., 1/d)`. -/
lemma parOcc_crit_lip {d : ℕ} (hd : 2 ≤ d) (T : Finset (Fin (d + 1))) (hT : T.card = d)
    (p : Fin (d + 1) → ℝ) (hp0 : ∀ c, 0 ≤ p c) (hp1 : ∀ c, p c ≤ 1)
    (hpout : ∀ c ∉ T, p c = 0) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ c ∈ T, |p c - (d : ℝ)⁻¹| ≤ δ) :
    |parOcc (lamc d) p - (d : ℝ)⁻¹| ≤ (d : ℝ) * lamc d * δ := by
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hlpos := lamc_pos hd
  have hprod_eq : ∏ c : Fin (d + 1), (1 - p c) = ∏ c ∈ T, (1 - p c) := by
    symm
    refine Finset.prod_subset (subset_univ T) fun c _ hc => ?_
    simp [hpout c hc]
  set P := ∏ c ∈ T, (1 - p c) with hPdef
  set Q := (1 - (d : ℝ)⁻¹) ^ d with hQdef
  have hP0 : 0 ≤ P := prod_nonneg fun c _ => by linarith [hp1 c]
  have hQ0 : 0 ≤ Q := pow_nonneg (by
    have : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
    linarith) d
  have hPQ : |P - Q| ≤ (d : ℝ) * δ := by
    have hQprod : Q = ∏ _c ∈ T, (1 - (d : ℝ)⁻¹) := by rw [hQdef, prod_const, hT]
    rw [hPdef, hQprod]
    have h := prod_sub_prod_le T (fun c => 1 - p c) (fun _ => 1 - (d : ℝ)⁻¹)
      (B := 1) (ε := δ) zero_le_one hδ0
      (fun c _ => by rw [abs_of_nonneg (by linarith [hp1 c])]; linarith [hp0 c])
      (fun _ _ => by
        have h1 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := by positivity
        have h2 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        rw [abs_of_nonneg (by linarith)]; linarith)
      (fun c hc => by
        have : (1 - p c) - (1 - (d : ℝ)⁻¹) = -(p c - (d : ℝ)⁻¹) := by ring
        rw [this, abs_neg]; exact hδ c hc)
    simpa [hT] using h
  unfold parOcc
  rw [hprod_eq, ← parOcc_crit_fixed hd, ← hQdef]
  have h1 : 1 ≤ 1 + lamc d * P := by nlinarith
  have h2 : 1 ≤ 1 + lamc d * Q := by nlinarith
  have hden : 1 ≤ (1 + lamc d * P) * (1 + lamc d * Q) := by nlinarith
  have hdiff : lamc d * P / (1 + lamc d * P) - lamc d * Q / (1 + lamc d * Q) =
      lamc d * (P - Q) / ((1 + lamc d * P) * (1 + lamc d * Q)) := by
    field_simp [show 1 + lamc d * P ≠ 0 by linarith, show 1 + lamc d * Q ≠ 0 by linarith]
    ring
  rw [hdiff, abs_div, abs_of_pos (by linarith : 0 < (1 + lamc d * P) * (1 + lamc d * Q)),
    abs_mul, abs_of_pos hlpos]
  calc lamc d * |P - Q| / ((1 + lamc d * P) * (1 + lamc d * Q))
      ≤ lamc d * |P - Q| / 1 :=
        div_le_div_of_nonneg_left (mul_nonneg hlpos.le (abs_nonneg _)) zero_lt_one hden
    _ = lamc d * |P - Q| := div_one _
    _ ≤ lamc d * ((d : ℝ) * δ) := mul_le_mul_of_nonneg_left hPQ hlpos.le
    _ = (d : ℝ) * lamc d * δ := by ring

/-- Single-coordinate global contraction of `angF lam` for `0 ≤ lam ≤ lamc d` (`C3-overlap.md` §3). -/
lemma angF_single_lip {d : ℕ} (hd : 2 ≤ d) {lam : ℝ} (hl0 : 0 ≤ lam) (hl : lam ≤ lamc d)
    (i₀ : Fin d) (y y' : Fin d → ℝ) (hother : ∀ i, i ≠ i₀ → y i = y' i) :
    |CriticalCounting.angF lam y - CriticalCounting.angF lam y'| ≤
      rhoC d * |y i₀ - y' i₀| := by
  have hlamc := lamc_pos hd
  have hρ0 : 0 ≤ rhoC d := (rhoC_pos hd).le
  set δ : Fin d → ℝ := fun i => y i - y' i with hδ
  have hδ_zero : ∀ i, i ≠ i₀ → δ i = 0 := fun i hi => by simp [hδ, hother i hi]
  have hφ := CriticalCounting.hasDerivAt_angF_line lam y' δ
  have hG : ∀ r : ℝ, HasDerivAt (fun r => r * (rhoC d * |δ i₀|)) (rhoC d * |δ i₀|) r := fun r => by
    simpa using (hasDerivAt_id r).mul_const (rhoC d * |δ i₀|)
  have hcmp := cs_compare hφ hG (fun r _ _ => by
    set x : Fin d → ℝ := fun i => y' i + r * δ i with hx
    set P := ∏ i, (Real.cosh (x i))⁻¹ with hP
    have hP0 : 0 ≤ P := prod_nonneg fun i _ => (inv_pos.2 (Real.cosh_pos _)).le
    set S := Real.sqrt lam * P with hS
    have hS0 : 0 ≤ S := mul_nonneg (Real.sqrt_nonneg _) hP0
    have hR : 0 < Real.sqrt (1 + S ^ 2) := Real.sqrt_pos.2 (by positivity)
    have hsum : ∑ i, Real.tanh (x i) * δ i = Real.tanh (x i₀) * δ i₀ := by
      rw [Finset.sum_eq_single i₀]
      · intro i _ hi; simp [hδ_zero i hi]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    have hderiv_eq : (Real.sqrt (1 + (Real.sqrt lam * P) ^ 2))⁻¹ *
        (Real.sqrt lam * (P * -∑ i, Real.tanh (x i) * δ i)) =
        -((Real.sqrt (1 + S ^ 2))⁻¹ * S * Real.tanh (x i₀)) * δ i₀ := by
      rw [hsum, hS]; ring
    rw [hderiv_eq, abs_mul, abs_neg, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ (Real.sqrt (1 + S ^ 2))⁻¹ * S)]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    set Pother := ∏ i ∈ univ.erase i₀, (Real.cosh (x i))⁻¹ with hPo
    have hPo0 : 0 ≤ Pother := prod_nonneg fun i _ => (inv_pos.2 (Real.cosh_pos _)).le
    have hPo1 : Pother ≤ 1 := prod_le_one₀ (fun i _ => (inv_pos.2 (Real.cosh_pos _)).le)
      (fun i _ => inv_le_one_of_one_le₀ (Real.one_le_cosh _))
    have hP_split : P = (Real.cosh (x i₀))⁻¹ * Pother := by
      rw [hP, hPo, ← Finset.mul_prod_erase univ _ (Finset.mem_univ i₀)]
    set A : ℝ := lam * Pother ^ 2 with hA
    have hA0 : 0 ≤ A := by positivity
    have hA_le : A ≤ lamc d := by
      have hPo2 : Pother ^ 2 ≤ 1 := by nlinarith
      nlinarith
    set u : ℝ := (Real.cosh (x i₀))⁻¹ ^ 2 with hu
    have hu0 : 0 < u := by positivity
    have htanh2 : Real.tanh (x i₀) ^ 2 = 1 - u := by
      rw [hu, Real.tanh_eq_sinh_div_cosh, div_pow, inv_pow]
      have hc := Real.cosh_sq' (x i₀)
      have hne : Real.cosh (x i₀) ^ 2 ≠ 0 := by positivity
      field_simp; linarith
    have hS2 : S ^ 2 = A * u := by
      rw [hS, hP_split, mul_pow, Real.sq_sqrt hl0, mul_pow, hA, hu]; ring
    have hsq_le : ((Real.sqrt (1 + S ^ 2))⁻¹ * S * |Real.tanh (x i₀)|) ^ 2 ≤ betaC d := by
      unfold betaC
      rw [mul_pow, mul_pow, inv_pow, Real.sq_sqrt (by positivity), sq_abs, hS2, htanh2]
      have h1 : 0 < 1 + A * u := by positivity
      have h2 : 0 < 1 + lamc d := by positivity
      have h3 : (1 + A * u)⁻¹ * (A * u) * (1 - u) = A * u * (1 - u) / (1 + A * u) := by ring
      rw [h3, div_le_div_iff₀ h1 h2]
      have hkey : A * u * (1 - u) * (1 + A) ≤ A * (1 + A * u) := by
        nlinarith [sq_nonneg (u - 1 / 2), mul_nonneg hA0 (sq_nonneg u)]
      have h4 : A * (1 + A * u) * (1 + lamc d) ≤ lamc d * (1 + A * u) * (1 + A) := by
        nlinarith [mul_nonneg hA0 hu0.le]
      have h5 : 0 < 1 + A := by positivity
      nlinarith
    calc (Real.sqrt (1 + S ^ 2))⁻¹ * S * |Real.tanh (x i₀)|
        = Real.sqrt (((Real.sqrt (1 + S ^ 2))⁻¹ * S * |Real.tanh (x i₀)|) ^ 2) :=
          (Real.sqrt_sq (by positivity)).symm
      _ ≤ rhoC d := Real.sqrt_le_sqrt hsq_le)
  have e1 : (fun i => y' i + 1 * δ i) = y := by funext i; simp [hδ]
  have e0 : (fun i => y' i + 0 * δ i) = y' := by funext i; simp
  rw [e1, e0] at hcmp
  simpa [hδ] using hcmp

/-- Single-coordinate contraction for `angA` over a general alphabet with `≤ d` active slots. -/
lemma angA_single_lip {α : Type*} [Fintype α] [DecidableEq α] {d : ℕ} (hd : 2 ≤ d)
    {lam : ℝ} (hl0 : 0 ≤ lam) (hl : lam ≤ lamc d) (T : Finset α) (hT : T.card ≤ d)
    (c₀ : α) (y y' : α → ℝ) (hy : ∀ c ∉ T, y c = 0) (hy' : ∀ c ∉ T, y' c = 0)
    (hother : ∀ c, c ≠ c₀ → y c = y' c) :
    |angA lam y - angA lam y'| ≤ rhoC d * |y c₀ - y' c₀| := by
  by_cases hc₀ : c₀ ∈ T
  · have e : ∀ z : α → ℝ, (∀ c ∉ T, z c = 0) →
        angA lam z = CriticalCounting.angF lam (SCHeat.N.h4a_pad (d := d) T z) := fun z hz => by
      unfold angA CriticalCounting.angF
      rw [SCHeat.N.h4a_pad_prod T hT z hz]
    rw [e y hy, e y' hy']
    have hmem : c₀ ∈ T.toList := Finset.mem_toList.2 hc₀
    obtain ⟨idx, hidx_lt, hidx_eq⟩ := List.mem_iff_getElem.1 hmem
    have hidx_d : idx < d := lt_of_lt_of_le (by simpa using hidx_lt) hT
    let i₀ : Fin d := ⟨idx, hidx_d⟩
    have hpad_at : ∀ z : α → ℝ, SCHeat.N.h4a_pad (d := d) T z i₀ = z c₀ := fun z => by
      unfold SCHeat.N.h4a_pad
      have hmlen : idx < (T.toList.map z).length := by simpa using hidx_lt
      rw [List.getD_eq_getElem _ _ hmlen, List.getElem_map, hidx_eq]
    have hpad_other : ∀ j : Fin d, j ≠ i₀ →
        SCHeat.N.h4a_pad (d := d) T y j = SCHeat.N.h4a_pad (d := d) T y' j := by
      intro j hj
      unfold SCHeat.N.h4a_pad
      by_cases hjlt : (j : ℕ) < T.toList.length
      · have h1 : (j : ℕ) < (T.toList.map y).length := by simpa using hjlt
        have h2 : (j : ℕ) < (T.toList.map y').length := by simpa using hjlt
        rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2,
          List.getElem_map, List.getElem_map]
        apply hother
        intro heq
        have hnd := T.nodup_toList
        have hinj := (List.nodup_iff_injective_getElem.1 hnd) (a₁ := ⟨j, hjlt⟩)
          (a₂ := ⟨idx, hidx_lt⟩) (heq.trans hidx_eq.symm)
        exact hj (Fin.ext (by simpa using congrArg Fin.val hinj))
      · have h1 : (T.toList.map y).length ≤ j := by simpa using hjlt
        have h2 : (T.toList.map y').length ≤ j := by simpa using hjlt
        rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
          List.getElem?_eq_none h1, List.getElem?_eq_none h2]
    have h := angF_single_lip hd hl0 hl i₀ _ _ hpad_other
    rwa [hpad_at y, hpad_at y'] at h
  · have heq : y = y' := by
      funext c
      by_cases hc : c = c₀
      · rw [hc, hy c₀ hc₀, hy' c₀ hc₀]
      · exact hother c hc
    rw [heq, sub_self, abs_zero]
    exact mul_nonneg (rhoC_pos hd).le (abs_nonneg _)

/-- `∑_{m=1}^n 1/√m ≤ 2√n`. -/
lemma sum_inv_sqrt_le (n : ℕ) :
    ∑ m ∈ Icc 1 n, (Real.sqrt (m : ℝ))⁻¹ ≤ 2 * Real.sqrt n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext m; simp only [mem_Icc, mem_insert]; omega
    rw [hIcc, sum_insert (by simp)]
    have hpos : 0 < Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_pos.2 (by positivity)
    have hstep : (Real.sqrt ((k + 1 : ℕ) : ℝ))⁻¹ ≤
        2 * Real.sqrt ((k + 1 : ℕ) : ℝ) - 2 * Real.sqrt k := by
      have hsq1 : Real.sqrt ((k + 1 : ℕ) : ℝ) ^ 2 = (k : ℝ) + 1 := by
        rw [Real.sq_sqrt (by positivity)]; push_cast; ring
      have hsq0 : Real.sqrt (k : ℝ) ^ 2 = (k : ℝ) := Real.sq_sqrt (Nat.cast_nonneg k)
      have hle : Real.sqrt (k : ℝ) ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) :=
        Real.sqrt_le_sqrt (by exact_mod_cast Nat.le_succ k)
      rw [inv_le_iff_one_le_mul₀ hpos]
      nlinarith [hsq1, hsq0, hle]
    linarith

lemma geom_sum_le_inv {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (n : ℕ) :
    ∑ k ∈ range n, ρ ^ k ≤ (1 - ρ)⁻¹ := by
  have h1 : (1 - ρ) * ∑ k ∈ range n, ρ ^ k = 1 - ρ ^ n := by
    induction n with
    | zero => simp
    | succ m ih => rw [sum_range_succ, mul_add, ih, pow_succ]; ring
  rw [← one_div, le_div_iff₀ (by linarith), mul_comm, h1]
  linarith [pow_nonneg hρ0 n]

lemma geom_tail_sum_le_aux {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (a b : ℕ) (hab : a ≤ b) :
    ∑ k ∈ Ico a b, ρ ^ k ≤ ρ ^ a / (1 - ρ) := by
  have h1 : (1 - ρ) * ∑ k ∈ Ico a b, ρ ^ k = ρ ^ a - ρ ^ b := by
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ m hm ih => rw [sum_Ico_succ_top hm, mul_add, ih, pow_succ]; ring
  rw [le_div_iff₀ (by linarith), mul_comm, h1]
  linarith [pow_nonneg hρ0 b]

/-- Geometric convolution with `1/√(h - k)`: `∑_{k < h} ρ^k / √(h - k) ≤ C / √h`. -/
lemma geom_conv_inv_sqrt {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : ℕ, 1 ≤ h →
      ∑ k ∈ range h, ρ ^ k / Real.sqrt ((h - k : ℕ) : ℝ) ≤ C / Real.sqrt h := by
  have hρinv : 1 < ρ⁻¹ := one_lt_inv_iff₀.2 ⟨hρ0, hρ1⟩
  obtain ⟨M, hM, hpoly⟩ := poly_le_rpow hρinv 1 (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨Real.sqrt 2 / (1 - ρ) + M / (ρ * (1 - ρ)), by positivity, fun h hh => ?_⟩
  set m := h / 2 with hmdef
  have hmh : m ≤ h := Nat.div_le_self h 2
  have hsplit : ∑ k ∈ range h, ρ ^ k / Real.sqrt ((h - k : ℕ) : ℝ) =
      (∑ k ∈ range m, ρ ^ k / Real.sqrt ((h - k : ℕ) : ℝ)) +
      ∑ k ∈ Ico m h, ρ ^ k / Real.sqrt ((h - k : ℕ) : ℝ) := by
    rw [← sum_range_add_sum_Ico _ hmh]
  rw [hsplit]
  have hhpos : (0 : ℝ) < h := by exact_mod_cast hh
  have hsqh : 0 < Real.sqrt h := Real.sqrt_pos.2 hhpos
  have hpart1 : ∑ k ∈ range m, ρ ^ k / Real.sqrt ((h - k : ℕ) : ℝ) ≤
      (Real.sqrt 2 / (1 - ρ)) / Real.sqrt h := by
    have hterm : ∀ k ∈ range m, ρ ^ k / Real.sqrt ((h - k : ℕ) : ℝ) ≤
        ρ ^ k * (Real.sqrt 2 / Real.sqrt h) := by
      intro k hk
      have hklt : k < m := mem_range.1 hk
      have hge : (h : ℝ) / 2 ≤ ((h - k : ℕ) : ℝ) := by
        have : h ≤ 2 * (h - k) := by omega
        have : (h : ℝ) ≤ 2 * ((h - k : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hsq : Real.sqrt h / Real.sqrt 2 ≤ Real.sqrt ((h - k : ℕ) : ℝ) := by
        rw [← Real.sqrt_div hhpos.le]
        exact Real.sqrt_le_sqrt hge
      have hinv : (Real.sqrt ((h - k : ℕ) : ℝ))⁻¹ ≤ Real.sqrt 2 / Real.sqrt h := by
        rw [inv_le_comm₀ (Real.sqrt_pos.2 (by linarith)) (by positivity)]
        simpa [one_div, inv_div] using hsq
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hinv (pow_nonneg hρ0.le k)
    calc ∑ k ∈ range m, ρ ^ k / Real.sqrt ((h - k : ℕ) : ℝ)
        ≤ ∑ k ∈ range m, ρ ^ k * (Real.sqrt 2 / Real.sqrt h) := sum_le_sum hterm
      _ = (∑ k ∈ range m, ρ ^ k) * (Real.sqrt 2 / Real.sqrt h) := (sum_mul _ _ _).symm
      _ ≤ (1 - ρ)⁻¹ * (Real.sqrt 2 / Real.sqrt h) :=
          mul_le_mul_of_nonneg_right (geom_sum_le_inv hρ0.le hρ1 m) (by positivity)
      _ = (Real.sqrt 2 / (1 - ρ)) / Real.sqrt h := by ring
  have hpart2 : ∑ k ∈ Ico m h, ρ ^ k / Real.sqrt ((h - k : ℕ) : ℝ) ≤
      (M / (ρ * (1 - ρ))) / Real.sqrt h := by
    have hterm : ∀ k ∈ Ico m h, ρ ^ k / Real.sqrt ((h - k : ℕ) : ℝ) ≤ ρ ^ k := by
      intro k hk
      have hklt : k < h := (mem_Ico.1 hk).2
      have h1 : (1 : ℝ) ≤ Real.sqrt ((h - k : ℕ) : ℝ) := by
        rw [← Real.sqrt_one]
        exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ h - k by omega))
      exact div_le_self (pow_nonneg hρ0.le k) h1
    have hρm : ρ ^ m * Real.sqrt h ≤ M / ρ := by
      have hph := hpoly h
      have h1 : Real.sqrt h ≤ 1 + (h : ℝ) := by
        have hsq : Real.sqrt h ≤ h := by
          calc Real.sqrt h ≤ Real.sqrt ((h : ℝ) ^ 2) :=
                Real.sqrt_le_sqrt (by nlinarith [show (1 : ℝ) ≤ h by exact_mod_cast hh])
            _ = h := Real.sqrt_sq hhpos.le
        linarith
      have h2 : (1 + (h : ℝ)) ≤ M * (ρ⁻¹) ^ ((1 / 2 : ℝ) * (h : ℝ)) := by simpa using hph
      have h3 : (ρ⁻¹) ^ ((1 / 2 : ℝ) * (h : ℝ)) = (ρ ^ ((1 / 2 : ℝ) * (h : ℝ)))⁻¹ := by
        rw [Real.inv_rpow hρ0.le]
      have hm_ge : (1 / 2 : ℝ) * (h : ℝ) - 1 ≤ (m : ℝ) := by
        have : h ≤ 2 * m + 1 := by omega
        have : (h : ℝ) ≤ 2 * (m : ℝ) + 1 := by exact_mod_cast this
        linarith
      have hρm_le : ρ ^ m ≤ ρ ^ ((1 / 2 : ℝ) * (h : ℝ)) * ρ⁻¹ := by
        have hstep := Real.rpow_le_rpow_of_exponent_ge hρ0 hρ1.le hm_ge
        rw [Real.rpow_natCast, Real.rpow_sub hρ0, Real.rpow_one, div_eq_mul_inv] at hstep
        exact hstep
      have hpos_rpow : 0 < ρ ^ ((1 / 2 : ℝ) * (h : ℝ)) := Real.rpow_pos_of_pos hρ0 _
      calc ρ ^ m * Real.sqrt h
          ≤ (ρ ^ ((1 / 2 : ℝ) * (h : ℝ)) * ρ⁻¹) * (M * (ρ ^ ((1 / 2 : ℝ) * (h : ℝ)))⁻¹) := by
            refine mul_le_mul hρm_le (h1.trans (h3 ▸ h2)) (Real.sqrt_nonneg _) (by positivity)
        _ = M * (ρ ^ ((1 / 2 : ℝ) * (h : ℝ)) * (ρ ^ ((1 / 2 : ℝ) * (h : ℝ)))⁻¹) * ρ⁻¹ := by ring
        _ = M / ρ := by rw [mul_inv_cancel₀ hpos_rpow.ne', mul_one, div_eq_mul_inv]
    calc ∑ k ∈ Ico m h, ρ ^ k / Real.sqrt ((h - k : ℕ) : ℝ)
        ≤ ∑ k ∈ Ico m h, ρ ^ k := sum_le_sum hterm
      _ ≤ ρ ^ m / (1 - ρ) := geom_tail_sum_le_aux hρ0.le hρ1 m h hmh
      _ ≤ (M / (ρ * (1 - ρ))) / Real.sqrt h := by
          rw [div_le_div_iff₀ (by linarith) hsqh]
          have : ρ ^ m * Real.sqrt h ≤ M / ρ := hρm
          have h1m : 0 < 1 - ρ := by linarith
          calc ρ ^ m * Real.sqrt h ≤ M / ρ := this
            _ = M / (ρ * (1 - ρ)) * (1 - ρ) := by field_simp [hρ0.ne', h1m.ne']
  rw [add_div]
  linarith

lemma sqrt_le_lin_add_const {α A x : ℝ} (hα : 0 < α) (hA : 0 ≤ A) (hx : 0 ≤ x) :
    A * Real.sqrt x ≤ α * x + A ^ 2 / (4 * α) := by
  have hsq : 0 ≤ (Real.sqrt α * Real.sqrt x - A / (2 * Real.sqrt α)) ^ 2 := sq_nonneg _
  have hsa : 0 < Real.sqrt α := Real.sqrt_pos.2 hα
  have h1 : (Real.sqrt α * Real.sqrt x) ^ 2 = α * x := by
    rw [mul_pow, Real.sq_sqrt hα.le, Real.sq_sqrt hx]
  have h2 : (A / (2 * Real.sqrt α)) ^ 2 = A ^ 2 / (4 * α) := by
    rw [div_pow, mul_pow, Real.sq_sqrt hα.le]; ring
  have h3 : 2 * (Real.sqrt α * Real.sqrt x) * (A / (2 * Real.sqrt α)) = A * Real.sqrt x := by
    field_simp [hsa.ne']
  nlinarith

/-- `R`-dichotomy: for `x ≤ M * R` (`R ≥ 1`), `A * (x / √R) ≤ α * x + A^2 * M / α`. -/
lemma r_dichotomy {M α A x R : ℝ} (hM : 0 ≤ M) (hα : 0 < α) (hA : 0 ≤ A) (hx : 0 ≤ x)
    (hR : 1 ≤ R) (hxR : x ≤ M * R) :
    A * (x / Real.sqrt R) ≤ α * x + A ^ 2 * M / α := by
  have hRpos : 0 < R := by linarith
  have hsqR : 0 < Real.sqrt R := Real.sqrt_pos.2 hRpos
  by_cases h : A / Real.sqrt R ≤ α
  · calc A * (x / Real.sqrt R) = (A / Real.sqrt R) * x := by ring
      _ ≤ α * x := mul_le_mul_of_nonneg_right h hx
      _ ≤ α * x + A ^ 2 * M / α := le_add_of_nonneg_right (by positivity)
  · push Not at h
    have hsq_lt : Real.sqrt R < A / α := (lt_div_iff₀ hα).2 (by
      have := (lt_div_iff₀ hsqR).1 h; linarith)
    have hR_eq : R / Real.sqrt R = Real.sqrt R := by
      rw [div_eq_iff hsqR.ne', Real.mul_self_sqrt hRpos.le]
    calc A * (x / Real.sqrt R)
        ≤ A * (M * R / Real.sqrt R) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hxR hsqR.le) hA
      _ = A * M * (R / Real.sqrt R) := by ring
      _ = A * M * Real.sqrt R := by rw [hR_eq]
      _ ≤ A * M * (A / α) := mul_le_mul_of_nonneg_left hsq_lt.le (mul_nonneg hA hM)
      _ = A ^ 2 * M / α := by ring
      _ ≤ α * x + A ^ 2 * M / α := le_add_of_nonneg_left (mul_nonneg hα.le hx)

/-- Corollary T (`C3-overlap.md` §2): for `R ≥ R1`, the `epsH`-weighted suffix sum converges. -/
lemma epsH_suffix_sum {d : ℕ} (hd : 2 ≤ d) (h₀ : ℕ) {C_h2 K_h2 C_suf : ℝ}
    (hC : 0 ≤ C_h2) (hK : 0 ≤ K_h2) (hS : 0 ≤ C_suf) :
    ∃ R1 : ℕ, 4 ≤ R1 ∧ ∃ C_T : ℝ, 0 ≤ C_T ∧ ∀ R : ℕ, R1 ≤ R → ∀ l : ℕ,
      ∑ t ∈ range (l - h₀ + 1), SCHeat.epsH d C_h2 h₀ (l - t) *
        Real.exp (K_h2 * C_suf * (Real.sqrt ((l - t : ℕ) : ℝ) +
          ((l - t : ℕ) : ℝ) / Real.sqrt (R : ℝ) + 1)) ≤ C_T := by
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hd0 : (0 : ℝ) < d := by linarith
  have hlogd : 0 < Real.log (d : ℝ) := Real.log_pos hd1
  set α : ℝ := Real.log (d : ℝ) / 8 with hαdef
  have hα : 0 < α := by positivity
  set R1 : ℕ := max 4 (⌈(4 * K_h2 * C_suf / Real.log (d : ℝ)) ^ 2⌉₊ + 1) with hR1def
  have hR1_4 : 4 ≤ R1 := le_max_left _ _
  set A : ℝ := C_h2 + K_h2 * C_suf with hAdef
  have hA0 : 0 ≤ A := by positivity
  set M_tail : ℝ := Real.exp (K_h2 * C_suf + A ^ 2 / (4 * α)) / (1 - Real.exp (-α)) with hMtdef
  set M_head : ℝ := ((h₀ + 1 : ℕ) : ℝ) *
    Real.exp (K_h2 * C_suf * (Real.sqrt h₀ + (h₀ : ℝ) + 1)) with hMhdef
  have h1m : 0 < 1 - Real.exp (-α) := by
    have : Real.exp (-α) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  refine ⟨R1, hR1_4, M_head + M_tail, by positivity, fun R hR l => ?_⟩
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hsqR : 0 < Real.sqrt (R : ℝ) := Real.sqrt_pos.2 hRpos
  have hrate : K_h2 * C_suf / Real.sqrt (R : ℝ) ≤ Real.log (d : ℝ) / 4 := by
    have hRge : (4 * K_h2 * C_suf / Real.log (d : ℝ)) ^ 2 ≤ (R : ℝ) := by
      have h1 : ⌈(4 * K_h2 * C_suf / Real.log (d : ℝ)) ^ 2⌉₊ ≤ R :=
        le_trans (le_trans (Nat.le_succ _) (le_max_right 4 _)) hR
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have hsq : 4 * K_h2 * C_suf / Real.log (d : ℝ) ≤ Real.sqrt (R : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 4 * K_h2 * C_suf / Real.log (d : ℝ))]
      exact Real.sqrt_le_sqrt hRge
    rw [div_le_div_iff₀ hsqR (by norm_num : (0 : ℝ) < 4)]
    have := (div_le_iff₀ hlogd).1 hsq
    linarith
  -- Reindex by `h = l - t` (each `h` appears at most once in `range (l + 1)`).
  set f : ℕ → ℝ := fun h => SCHeat.epsH d C_h2 h₀ h *
    Real.exp (K_h2 * C_suf * (Real.sqrt (h : ℝ) + (h : ℝ) / Real.sqrt (R : ℝ) + 1))
  have hf0 : ∀ h, 0 ≤ f h := fun h => by
    unfold f SCHeat.epsH; split_ifs <;> positivity
  have hsum_reindex : ∑ t ∈ range (l - h₀ + 1), f (l - t) ≤ ∑ h ∈ range (l + 1), f h := by
    have hinj : Set.InjOn (fun t => l - t) (range (l - h₀ + 1) : Set ℕ) := by
      intro t₁ ht₁ t₂ ht₂ heq
      dsimp only at heq
      have h1 : t₁ ≤ l := by simp at ht₁; omega
      have h2 : t₂ ≤ l := by simp at ht₂; omega
      omega
    rw [← Finset.sum_image (f := f) hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => ?_) (fun h _ _ => hf0 h)
    obtain ⟨t, ht, rfl⟩ := mem_image.1 hh
    exact mem_range.2 (by omega)
  -- Split `range (l + 1)` into `h ≤ h₀` and `h > h₀`.
  have hsplit : ∑ h ∈ range (l + 1), f h =
      (∑ h ∈ (range (l + 1)).filter (fun h => h ≤ h₀), f h) +
      ∑ h ∈ (range (l + 1)).filter (fun h => ¬ h ≤ h₀), f h := by
    rw [Finset.sum_filter_add_sum_filter_not]
  have hhead : ∑ h ∈ (range (l + 1)).filter (fun h => h ≤ h₀), f h ≤ M_head := by
    have hsub : (range (l + 1)).filter (fun h => h ≤ h₀) ⊆ range (h₀ + 1) := fun h hh =>
      mem_range.2 (Nat.lt_succ_of_le (mem_filter.1 hh).2)
    have hterm : ∀ h ∈ range (h₀ + 1), f h ≤
        Real.exp (K_h2 * C_suf * (Real.sqrt h₀ + (h₀ : ℝ) + 1)) := by
      intro h hh
      have hhle : h ≤ h₀ := Nat.lt_succ_iff.1 (mem_range.1 hh)
      have h1sq : (1 : ℝ) ≤ Real.sqrt (R : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast (show 1 ≤ R by omega))
      unfold f SCHeat.epsH
      rw [if_pos hhle, one_mul]
      refine Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hK hS))
      have h1 : Real.sqrt (h : ℝ) ≤ Real.sqrt h₀ := Real.sqrt_le_sqrt (by exact_mod_cast hhle)
      have h2 : (h : ℝ) / Real.sqrt (R : ℝ) ≤ (h₀ : ℝ) :=
        (div_le_self (Nat.cast_nonneg h) h1sq).trans (by exact_mod_cast hhle)
      linarith
    calc ∑ h ∈ (range (l + 1)).filter (fun h => h ≤ h₀), f h
        ≤ ∑ h ∈ range (h₀ + 1), f h :=
          sum_le_sum_of_subset_of_nonneg hsub (fun h _ _ => hf0 h)
      _ ≤ ∑ _h ∈ range (h₀ + 1), Real.exp (K_h2 * C_suf * (Real.sqrt h₀ + (h₀ : ℝ) + 1)) :=
          sum_le_sum hterm
      _ = M_head := by simp [M_head]
  have htail : ∑ h ∈ (range (l + 1)).filter (fun h => ¬ h ≤ h₀), f h ≤ M_tail := by
    have hterm : ∀ h ∈ (range (l + 1)).filter (fun h => ¬ h ≤ h₀),
        f h ≤ Real.exp (K_h2 * C_suf + A ^ 2 / (4 * α)) * (Real.exp (-α)) ^ h := by
      intro h hh
      have hhgt : ¬ h ≤ h₀ := (mem_filter.1 hh).2
      unfold f SCHeat.epsH
      rw [if_neg hhgt]
      have hsqrt_pow : ((Real.sqrt (d : ℝ))⁻¹) ^ h = Real.exp (-(Real.log (d : ℝ) / 2 * (h : ℝ))) := by
        have hsd : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 hd0
        rw [inv_pow, ← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_mul hd0.le,
          ← Real.rpow_neg hd0.le, Real.rpow_def_of_pos hd0]
        congr 1; ring
      rw [hsqrt_pow, mul_assoc, ← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul,
        ← Real.exp_add]
      refine Real.exp_le_exp.2 ?_
      have hsq_lin := sqrt_le_lin_add_const hα hA0 (Nat.cast_nonneg h)
      have hlin : K_h2 * C_suf * ((h : ℝ) / Real.sqrt (R : ℝ)) ≤
          (Real.log (d : ℝ) / 4) * (h : ℝ) := by
        calc K_h2 * C_suf * ((h : ℝ) / Real.sqrt (R : ℝ))
            = (K_h2 * C_suf / Real.sqrt (R : ℝ)) * (h : ℝ) := by ring
          _ ≤ (Real.log (d : ℝ) / 4) * (h : ℝ) :=
              mul_le_mul_of_nonneg_right hrate (Nat.cast_nonneg h)
      have hgoal : C_h2 * Real.sqrt (h : ℝ) + (-(Real.log (d : ℝ) / 2 * (h : ℝ)) +
          K_h2 * C_suf * (Real.sqrt (h : ℝ) + (h : ℝ) / Real.sqrt (R : ℝ) + 1)) =
          A * Real.sqrt (h : ℝ) + K_h2 * C_suf * ((h : ℝ) / Real.sqrt (R : ℝ)) -
            Real.log (d : ℝ) / 2 * (h : ℝ) + K_h2 * C_suf := by
        rw [hAdef]; ring
      rw [hgoal]
      rw [hαdef] at hsq_lin ⊢
      linarith
    calc ∑ h ∈ (range (l + 1)).filter (fun h => ¬ h ≤ h₀), f h
        ≤ ∑ h ∈ (range (l + 1)).filter (fun h => ¬ h ≤ h₀),
            Real.exp (K_h2 * C_suf + A ^ 2 / (4 * α)) * (Real.exp (-α)) ^ h := sum_le_sum hterm
      _ ≤ ∑ h ∈ range (l + 1),
            Real.exp (K_h2 * C_suf + A ^ 2 / (4 * α)) * (Real.exp (-α)) ^ h :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ = Real.exp (K_h2 * C_suf + A ^ 2 / (4 * α)) * ∑ h ∈ range (l + 1), (Real.exp (-α)) ^ h := by
          rw [← mul_sum]
      _ ≤ Real.exp (K_h2 * C_suf + A ^ 2 / (4 * α)) * (1 - Real.exp (-α))⁻¹ :=
          mul_le_mul_of_nonneg_left
            (geom_sum_le_inv (Real.exp_pos _).le (Real.exp_lt_one_iff.2 (by linarith)) _)
            (Real.exp_pos _).le
      _ = M_tail := by rw [hMtdef, ← div_eq_mul_inv]
  exact hsum_reindex.trans (by rw [hsplit]; linarith)

/-! ## Section 2: General `SCHeat` tree-message defect lemmas -/

section heatTreeLemmas

variable {α : Type*} [Fintype α] [DecidableEq α]

lemma marg_mem_unit (S : Finset (List α)) (lam : List α → ℝ) (hlam : ∀ v ∈ S, 0 ≤ lam v)
    (x : List α) : 0 ≤ marg S lam x ∧ marg S lam x ≤ 1 := by
  have hw : ∀ I : Cfg S, 0 ≤ wt S lam I := fun I => by
    unfold wt SCAn.Poisson.hcWt
    exact prod_nonneg fun u hu => hlam u (((SCAn.Poisson.mem_indepSets_iff (treeG α)).1 I.2).1 hu)
  have hempty : (∅ : Finset (List α)) ∈ indepSets (treeG α) S :=
    (SCAn.Poisson.mem_indepSets_iff (treeG α)).2 ⟨empty_subset _, fun u hu => absurd hu (notMem_empty u)⟩
  have h1Z : 1 ≤ hcZ S lam := by
    unfold hcZ
    have h := Finset.single_le_sum (f := fun I : Cfg S => wt S lam I)
      (fun I _ => hw I) (mem_univ (⟨∅, hempty⟩ : Cfg S))
    simpa [wt, SCAn.Poisson.hcWt] using h
  have hZpos : 0 < hcZ S lam := lt_of_lt_of_le one_pos h1Z
  have hind : ∀ J, 0 ≤ ind x J ∧ ind x J ≤ 1 := fun J => by unfold ind; split_ifs <;> norm_num
  unfold marg hcE
  constructor
  · exact div_nonneg (sum_nonneg fun I _ => mul_nonneg (hw I) (hind _).1) hZpos.le
  · rw [div_le_one hZpos]
    unfold hcZ
    exact sum_le_sum fun I _ => mul_le_of_le_one_right (hw I) (hind _).2

/-- Messages on any tree with `0 ≤ lam ≤ lamc d` lie in `[0, betaC d]`. -/
lemma occMsg_mem_beta {d : ℕ} (hd : 2 ≤ d) (S : Finset (List α)) (lam : List α → ℝ)
    (hlam : ∀ v ∈ S, 0 ≤ lam v ∧ lam v ≤ lamc d) (u : List α) :
    0 ≤ occMsg S lam u ∧ occMsg S lam u ≤ betaC d := by
  rw [SCHeat.tree_rec S lam (fun v hv => (hlam v hv).1) u]
  split_ifs with hu
  · refine SCHeat.N.h4a_parOcc_mem hd (hlam u hu).1 (hlam u hu).2 _ (fun i => ?_) (fun i => ?_)
    · exact (marg_mem_unit _ lam (fun v hv => (hlam v (mem_filter.1 hv).1).1) _).1
    · exact (marg_mem_unit _ lam (fun v hv => (hlam v (mem_filter.1 hv).1).1) _).2
  · exact ⟨le_rfl, (betaC_pos hd).le⟩

/-- Posterior messages lie in `[0, 1]`. -/
lemma postMsg_mem_unit {d : ℕ} (hd : 2 ≤ d) (S : Finset (List α)) (lam : List α → ℝ)
    (hlam : ∀ v ∈ S, 0 ≤ lam v ∧ lam v ≤ lamc d) (l : ℕ) (β : Finset (List α)) (u : List α) :
    0 ≤ postMsg S lam l β u ∧ postMsg S lam l β u ≤ 1 := by
  unfold postMsg
  split_ifs with hl
  · unfold ind; split_ifs <;> norm_num
  · have h := occMsg_mem_beta hd (truncPin S l β) lam
      (fun v hv => hlam v (mem_filter.1 (mem_filter.1 hv).1).1) u
    exact ⟨h.1, h.2.trans (betaC_lt_one hd).le⟩

lemma thetaInf_le_one {d : ℕ} (hd : 2 ≤ d) (S : Finset (List α)) (lam : List α → ℝ)
    (hlam : ∀ v ∈ S, 0 ≤ lam v ∧ lam v ≤ lamc d) (l : ℕ) (v : List α) :
    thetaInf d S lam l v ≤ 1 := by
  have hd0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := by positivity
  have hd1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ d by omega))
  unfold thetaInf
  refine sup'_le _ _ fun u _ => max_le ?_ (sup'_le _ _ fun β' _ => ?_)
  · have h := occMsg_mem_beta hd S lam hlam u
    have h1 : occMsg S lam u ≤ 1 := h.2.trans (betaC_lt_one hd).le
    rw [abs_le]; constructor <;> linarith
  · have h := postMsg_mem_unit hd S lam hlam l β' u
    rw [abs_le]; constructor <;> linarith

lemma thetaB_le_one {d : ℕ} (hd : 2 ≤ d) (S : Finset (List α)) (lam : List α → ℝ)
    (hlam : ∀ v ∈ S, 0 ≤ lam v ∧ lam v ≤ lamc d) (l : ℕ) (β : Finset (List α)) (v : List α) :
    thetaB d S lam l β v ≤ 1 := by
  have hd0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := by positivity
  have hd1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (show 1 ≤ d by omega))
  unfold thetaB
  refine sup'_le _ _ fun u _ => max_le ?_ ?_
  · have h := occMsg_mem_beta hd S lam hlam u
    have h1 : occMsg S lam u ≤ 1 := h.2.trans (betaC_lt_one hd).le
    rw [abs_le]; constructor <;> linarith
  · have h := postMsg_mem_unit hd S lam hlam l β u
    rw [abs_le]; constructor <;> linarith

/-- Angle recursion for `occMsg` under `0 ≤ lam ≤ lamc d` (extends `h4a_ang_rec` to allow `0`). -/
lemma occMsg_ang_rec {d : ℕ} (hd : 2 ≤ d) (S : Finset (List α)) (lam : List α → ℝ)
    (hlam : ∀ v ∈ S, 0 ≤ lam v ∧ lam v ≤ lamc d) (u : List α) :
    am_ang (1 - occMsg S lam u) =
      if u ∈ S then angA (lam u) (fun i => am_ang (1 - occMsg S lam (u ++ [i]))) else 0 := by
  have hr := SCHeat.tree_rec S lam (fun v hv => (hlam v hv).1) u
  split_ifs with hu
  · rw [if_pos hu] at hr
    have hm := fun i => occMsg_mem_beta hd S lam hlam (u ++ [i])
    have hβ1 := betaC_lt_one hd
    have hq0 : ∀ i, 0 < 1 - occMsg S lam (u ++ [i]) := fun i => by linarith [(hm i).2]
    have hq1 : ∀ i, 1 - occMsg S lam (u ++ [i]) ≤ 1 := fun i => by linarith [(hm i).1]
    symm
    refine SCHeat.N.h4a_angA_ang (hlam u hu).1 _ hq0 hq1 ?_
    rw [hr]
    simp only [parOcc]
    have hx : 0 ≤ lam u * ∏ i, (1 - occMsg S lam (u ++ [i])) :=
      mul_nonneg (hlam u hu).1 (prod_nonneg fun i _ => (hq0 i).le)
    set x := lam u * ∏ i, (1 - occMsg S lam (u ++ [i]))
    have h1x : 1 + x ≠ 0 := by linarith
    have e : 1 - x / (1 + x) = 1 / (1 + x) := by
      rw [eq_div_iff h1x, sub_mul, div_mul_cancel₀ x h1x]; ring
    rw [e, one_div_one_div]
  · rw [if_neg hu] at hr
    rw [hr, sub_zero, am_ang_one]

/-- Angle of `occMsg` lies in `[0, am_A0 d]`. -/
lemma ang_occMsg_mem {d : ℕ} (hd : 2 ≤ d) (S : Finset (List α)) (lam : List α → ℝ)
    (hlam : ∀ v ∈ S, 0 ≤ lam v ∧ lam v ≤ lamc d) (u : List α) :
    0 ≤ am_ang (1 - occMsg S lam u) ∧ am_ang (1 - occMsg S lam u) ≤ am_A0 d := by
  have hm := occMsg_mem_beta hd S lam hlam u
  have hβ1 := betaC_lt_one hd
  have hq0 : 0 < 1 - occMsg S lam u := by linarith [hm.2]
  have hq1 : 1 - occMsg S lam u ≤ 1 := by linarith [hm.1]
  refine ⟨am_ang_nonneg _, ?_⟩
  have hlc := lamc_pos hd
  have hge : 1 / (1 + lamc d) ≤ 1 - occMsg S lam u := by
    have : 1 - betaC d = 1 / (1 + lamc d) := by unfold betaC; field_simp [show 1 + lamc d ≠ 0 by linarith]; ring
    linarith [hm.2]
  exact am_ang_le hd hge

/-- `|occMsg - 1/d| ≤ 2 * |am_ang (1 - occMsg) - am_y0 d|`. -/
lemma occMsg_sub_inv_le_ang {d : ℕ} (hd : 2 ≤ d) (S : Finset (List α)) (lam : List α → ℝ)
    (hlam : ∀ v ∈ S, 0 ≤ lam v ∧ lam v ≤ lamc d) (u : List α) :
    |occMsg S lam u - (d : ℝ)⁻¹| ≤ 2 * |am_ang (1 - occMsg S lam u) - am_y0 d| := by
  have hm := occMsg_mem_beta hd S lam hlam u
  have hβ1 := betaC_lt_one hd
  have hv := cs_v_eq (v := 1 - occMsg S lam u) (by linarith [hm.2]) (by linarith [hm.1])
  have hocc : occMsg S lam u = Real.tanh (am_ang (1 - occMsg S lam u)) ^ 2 := by linarith
  have hy0 : (d : ℝ)⁻¹ = Real.tanh (am_y0 d) ^ 2 := by rw [cs_tanh_y0_sq hd, one_div]
  conv_lhs => rw [hocc, hy0]
  exact cs_tanh_sq_lip _ _

/-- Complete critical `d`-ary subtree of depth `h` below `v` in `S` (`C3-overlap.md` Lemma D(i)). -/
def FullCritDepth (d : ℕ) (S : Finset (List α)) (lam : List α → ℝ) (v : List α) (h : ℕ) : Prop :=
  (0 < h → v ∈ S) ∧
  ∀ w ∈ S, v <+: w → w.length < v.length + h →
    lam w = lamc d ∧ (univ.filter (fun i : α => w ++ [i] ∈ S)).card = d

/-- **Lemma D(i) on `SCHeat` trees** (`C3-overlap.md` §2): a vertex with `h` complete critical
`d`-ary levels below it in `S` has angle within `C / √(h + 1)` of `am_y0 d` and occupancy within
`2C / √(h + 1)` of `1/d`. -/
lemma occMsg_fullCrit_close {d : ℕ} (hd : 2 ≤ d) :
    ∃ C_reg : ℝ, 1 ≤ C_reg ∧ ∀ (S : Finset (List α)) (lam : List α → ℝ),
      (∀ w ∈ S, 0 ≤ lam w ∧ lam w ≤ lamc d) → ∀ (v : List α) (h : ℕ),
        FullCritDepth d S lam v h →
          |am_ang (1 - occMsg S lam v) - am_y0 d| ≤ C_reg / Real.sqrt ((h : ℝ) + 1) ∧
          |occMsg S lam v - (d : ℝ)⁻¹| ≤ 2 * C_reg / Real.sqrt ((h : ℝ) + 1) := by
  obtain ⟨C, hC, hnear⟩ := SCAng.critSSMGen_near hd
  refine ⟨max 1 C, le_max_left _ _, fun S lam hlam v h hfc => ?_⟩
  -- Recursively embed `List (Fin d)` into `List α` below `v` using the `d` live children at each node.
  let step : List α → Fin d → List α := fun w j =>
    let T := univ.filter (fun i : α => w ++ [i] ∈ S)
    if hcard : T.card = d then w ++ [((T.equivFinOfCardEq hcard).symm j).1] else w
  let emb : List (Fin d) → List α := fun γ => γ.foldl step v
  have hemb_nil : emb [] = v := rfl
  have hemb_snoc : ∀ γ (j : Fin d), emb (γ ++ [j]) = step (emb γ) j := fun γ j => by
    simp [emb, List.foldl_append]
  have hemb_pref : ∀ γ, γ.length < h →
      emb γ ∈ S ∧ v <+: emb γ ∧ (emb γ).length = v.length + γ.length := by
    intro γ
    induction γ using List.reverseRecOn with
    | nil => intro hpos; exact ⟨hfc.1 hpos, List.prefix_refl v, by simp [emb]⟩
    | append_singleton γ j ih =>
      intro hlen
      have hlt : γ.length < h := by simp at hlen; omega
      obtain ⟨hmem, hp, hl⟩ := ih hlt
      have hfc_w := hfc.2 (emb γ) hmem hp (by omega)
      rw [hemb_snoc]
      simp only [step, dif_pos hfc_w.2]
      have hch_mem : emb γ ++ [(((univ.filter (fun i : α => emb γ ++ [i] ∈ S)).equivFinOfCardEq
          hfc_w.2).symm j).1] ∈ S :=
        (mem_filter.1 (((univ.filter (fun i : α => emb γ ++ [i] ∈ S)).equivFinOfCardEq
          hfc_w.2).symm j).2).2
      exact ⟨hch_mem, hp.trans (List.prefix_append _ _), by simp [hl]; omega⟩
  let y : List (Fin d) → ℝ := fun γ => am_ang (1 - occMsg S lam (emb γ))
  have hang : IsAngTree d h (fun _ => lamc d) y := by
    refine
      { act_nonneg := fun _ _ => (lamc_pos hd).le
        act_le := fun _ _ => le_rfl
        recur := fun γ hγ => ?_
        leaf_nonneg := fun γ _ => (ang_occMsg_mem hd S lam hlam (emb γ)).1
        leaf_le := fun γ _ => (ang_occMsg_mem hd S lam hlam (emb γ)).2 }
    obtain ⟨hmem, hp, hl⟩ := hemb_pref γ hγ
    have hfc_w := hfc.2 (emb γ) hmem hp (by omega)
    set w := emb γ with hwdef
    set T := univ.filter (fun i : α => w ++ [i] ∈ S) with hTdef
    have hcard : T.card = d := hfc_w.2
    have hrec := occMsg_ang_rec hd S lam hlam w
    rw [if_pos hmem, hfc_w.1] at hrec
    change am_ang (1 - occMsg S lam w) = _
    rw [hrec]
    unfold angA CriticalCounting.angF
    congr 2
    have hprod1 : ∏ i : α, (Real.cosh (am_ang (1 - occMsg S lam (w ++ [i]))))⁻¹ =
        ∏ i ∈ T, (Real.cosh (am_ang (1 - occMsg S lam (w ++ [i]))))⁻¹ := by
      symm
      refine Finset.prod_subset (subset_univ T) fun i _ hi => ?_
      have hnotS : w ++ [i] ∉ S := by simpa [hTdef] using hi
      have h0 : occMsg S lam (w ++ [i]) = 0 := by
        rw [SCHeat.tree_rec S lam (fun u hu => (hlam u hu).1), if_neg hnotS]
      simp [h0, am_ang_one]
    rw [hprod1, ← Finset.prod_coe_sort T]
    let e : Fin d ≃ {i // i ∈ T} := (T.equivFinOfCardEq hcard).symm
    rw [← Equiv.prod_comp e (fun x : {i // i ∈ T} =>
      (Real.cosh (am_ang (1 - occMsg S lam (w ++ [x.1]))))⁻¹)]
    refine Finset.prod_congr rfl fun j _ => ?_
    have heq : emb (γ ++ [j]) = w ++ [(e j).1] := by
      rw [hemb_snoc]
      change (if hcard' : #T = d then w ++ [((T.equivFinOfCardEq hcard').symm j).1] else w) =
        w ++ [(e j).1]
      rw [dif_pos hcard]
    simp only [y, heq]
  have h1 : |am_ang (1 - occMsg S lam v) - am_y0 d| ≤ C / Real.sqrt ((h : ℝ) + 1) := by
    simpa [y, hemb_nil] using hnear h (fun _ => lamc d) y hang (fun _ _ => rfl)
  have h2 : |am_ang (1 - occMsg S lam v) - am_y0 d| ≤ max 1 C / Real.sqrt ((h : ℝ) + 1) :=
    h1.trans (div_le_div_of_nonneg_right (le_max_right 1 C) (Real.sqrt_nonneg _))
  refine ⟨h2, (occMsg_sub_inv_le_ang hd S lam hlam v).trans ?_⟩
  calc 2 * |am_ang (1 - occMsg S lam v) - am_y0 d|
      ≤ 2 * (max 1 C / Real.sqrt ((h : ℝ) + 1)) := by gcongr
    _ = 2 * max 1 C / Real.sqrt ((h : ℝ) + 1) := by ring

/-- **Lemma D(ii) on `SCHeat` trees** (`C3-overlap.md` §2): geometric contraction along a spine
with `d - 1` side children bounded by `M_side`. -/
lemma spine_ang_recur {d : ℕ} (hd : 2 ≤ d) (S : Finset (List α)) (lam : List α → ℝ)
    (hlam : ∀ w ∈ S, 0 ≤ lam w ∧ lam w ≤ lamc d) (sp : List α) (m : ℕ) (hm : m ≤ sp.length)
    (M_side : ℕ → ℝ) (hM0 : ∀ k, 0 ≤ M_side k)
    (hsp : ∀ k (hk : k < m),
      let w := sp.take k
      let c := sp[k]'(lt_of_lt_of_le hk hm)
      let T := univ.filter (fun i : α => w ++ [i] ∈ S)
      w ∈ S ∧ lam w = lamc d ∧ (insert c T).card = d ∧
      ∀ i ∈ (insert c T).erase c, |am_ang (1 - occMsg S lam (w ++ [i])) - am_y0 d| ≤ M_side k) :
    ∀ i ≤ m,
      |am_ang (1 - occMsg S lam (sp.take i)) - am_y0 d| ≤
        (rhoC d) ^ (m - i) * am_A0 d +
          ((d : ℝ) - 1) * ∑ k ∈ range (m - i), (rhoC d) ^ k * M_side (i + k) := by
  have hstep : ∀ k (hk : k < m),
      |am_ang (1 - occMsg S lam (sp.take k)) - am_y0 d| ≤
        rhoC d * |am_ang (1 - occMsg S lam (sp.take (k + 1))) - am_y0 d| +
          ((d : ℝ) - 1) * M_side k := by
    intro k hk
    obtain ⟨hwS, hwlam, hUcard, hside⟩ := hsp k hk
    set w := sp.take k with hwdef
    set c : α := sp[k]'(lt_of_lt_of_le hk hm) with hcdef
    set T := univ.filter (fun i : α => w ++ [i] ∈ S) with hTdef
    set U := insert c T with hUdef
    let e : Fin d ≃ {i // i ∈ U} := (U.equivFinOfCardEq hUcard).symm
    let i₀ : Fin d := e.symm ⟨c, mem_insert_self c T⟩
    have hei0 : (e i₀).1 = c := by simp [i₀]
    let y : Fin d → ℝ := fun j => am_ang (1 - occMsg S lam (w ++ [(e j).1]))
    have hrec := occMsg_ang_rec hd S lam hlam w
    rw [if_pos hwS, hwlam] at hrec
    have hyw : am_ang (1 - occMsg S lam w) = CriticalCounting.angF (lamc d) y := by
      rw [hrec]
      unfold angA CriticalCounting.angF
      congr 2
      have hprod1 : ∏ i : α, (Real.cosh (am_ang (1 - occMsg S lam (w ++ [i]))))⁻¹ =
          ∏ i ∈ U, (Real.cosh (am_ang (1 - occMsg S lam (w ++ [i]))))⁻¹ := by
        symm
        refine Finset.prod_subset (subset_univ U) fun i _ hi => ?_
        have hiT : i ∉ T := fun h => hi (mem_insert_of_mem h)
        have hnotS : w ++ [i] ∉ S := by simpa [hTdef] using hiT
        have h0 : occMsg S lam (w ++ [i]) = 0 := by
          rw [SCHeat.tree_rec S lam (fun u hu => (hlam u hu).1), if_neg hnotS]
        simp [h0, am_ang_one]
      rw [hprod1, ← Finset.prod_coe_sort U]
      exact (Equiv.prod_comp e (fun x : {i // i ∈ U} =>
        (Real.cosh (am_ang (1 - occMsg S lam (w ++ [x.1]))))⁻¹)).symm
    have hy0_eq : am_y0 d = CriticalCounting.angF (lamc d) (fun _ : Fin d => am_y0 d) := by
      rw [← amF_eq_angF, am_F_const hd]
    let zmid : Fin d → ℝ := Function.update y i₀ (am_y0 d)
    have h1 : |CriticalCounting.angF (lamc d) y - CriticalCounting.angF (lamc d) zmid| ≤
        rhoC d * |y i₀ - am_y0 d| := by
      have h := angF_single_lip hd (lamc_pos hd).le le_rfl i₀ y zmid
        (fun j hj => (Function.update_of_ne hj _ y).symm)
      simpa [zmid] using h
    have h2 : |CriticalCounting.angF (lamc d) zmid -
        CriticalCounting.angF (lamc d) (fun _ : Fin d => am_y0 d)| ≤ ((d : ℝ) - 1) * M_side k := by
      have hr := SCAng.root_lip (lamc_pos hd).le zmid (fun _ : Fin d => am_y0 d)
      refine hr.trans ?_
      have hsum : ∑ j : Fin d, |zmid j - am_y0 d| =
          ∑ j ∈ (univ : Finset (Fin d)).erase i₀, |y j - am_y0 d| := by
        rw [← Finset.add_sum_erase univ _ (mem_univ i₀)]
        simp only [zmid, Function.update_self, sub_self, abs_zero, zero_add]
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Function.update_of_ne (mem_erase.1 hj).1]
      rw [hsum]
      have hle : ∑ j ∈ (univ : Finset (Fin d)).erase i₀, |y j - am_y0 d| ≤
          ∑ _j ∈ (univ : Finset (Fin d)).erase i₀, M_side k := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hne : (e j).1 ≠ c := by
          intro heq
          apply (mem_erase.1 hj).1
          apply e.injective
          apply Subtype.ext
          rw [heq, hei0]
        exact hside (e j).1 (mem_erase.2 ⟨hne, (e j).2⟩)
      refine hle.trans (le_of_eq ?_)
      rw [sum_const, card_erase_of_mem (mem_univ i₀), card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [Nat.cast_sub (show 1 ≤ d by omega), Nat.cast_one]
    have htake : w ++ [c] = sp.take (k + 1) := by
      rw [List.take_succ_eq_append_getElem (lt_of_lt_of_le hk hm)]
    have hyi0 : y i₀ = am_ang (1 - occMsg S lam (sp.take (k + 1))) := by
      simp only [y, hei0, htake]
    conv_lhs => rw [hyw, hy0_eq]
    calc |CriticalCounting.angF (lamc d) y - CriticalCounting.angF (lamc d) (fun _ => am_y0 d)|
        ≤ |CriticalCounting.angF (lamc d) y - CriticalCounting.angF (lamc d) zmid| +
          |CriticalCounting.angF (lamc d) zmid - CriticalCounting.angF (lamc d) (fun _ => am_y0 d)| :=
          abs_sub_le _ _ _
      _ ≤ rhoC d * |y i₀ - am_y0 d| + ((d : ℝ) - 1) * M_side k := add_le_add h1 h2
      _ = rhoC d * |am_ang (1 - occMsg S lam (sp.take (k + 1))) - am_y0 d| +
            ((d : ℝ) - 1) * M_side k := by rw [hyi0]
  -- Induction on `n = m - i`
  intro i hi
  suffices ∀ n : ℕ, ∀ i : ℕ, i + n = m →
      |am_ang (1 - occMsg S lam (sp.take i)) - am_y0 d| ≤
        (rhoC d) ^ n * am_A0 d +
          ((d : ℝ) - 1) * ∑ k ∈ range n, (rhoC d) ^ k * M_side (i + k) by
    exact this (m - i) i (Nat.add_sub_of_le hi)
  intro n
  induction n with
  | zero =>
    intro i hi
    simp only [pow_zero, one_mul, range_zero, sum_empty, mul_zero, add_zero]
    have h1 := ang_occMsg_mem hd S lam hlam (sp.take i)
    have h2 : 0 ≤ am_y0 d ∧ am_y0 d ≤ am_A0 d := ⟨am_y0_nonneg d, am_y0_le_A0 hd⟩
    rw [abs_le]; constructor <;> linarith
  | succ n ih =>
    intro i hin
    have hilt : i < m := by omega
    have hs := hstep i hilt
    have hih := ih (i + 1) (by omega)
    have hsum : ∑ k ∈ range (n + 1), (rhoC d) ^ k * M_side (i + k) =
        M_side i + rhoC d * ∑ k ∈ range n, (rhoC d) ^ k * M_side (i + 1 + k) := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, one_mul, add_zero, Finset.mul_sum]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [pow_succ']
      have : i + (k + 1) = i + 1 + k := by omega
      rw [this]; ring
    have hρ0 : 0 ≤ rhoC d := (rhoC_pos hd).le
    calc |am_ang (1 - occMsg S lam (sp.take i)) - am_y0 d|
        ≤ rhoC d * |am_ang (1 - occMsg S lam (sp.take (i + 1))) - am_y0 d| +
            ((d : ℝ) - 1) * M_side i := hs
      _ ≤ rhoC d * ((rhoC d) ^ n * am_A0 d +
            ((d : ℝ) - 1) * ∑ k ∈ range n, (rhoC d) ^ k * M_side (i + 1 + k)) +
            ((d : ℝ) - 1) * M_side i := by gcongr
      _ = (rhoC d) ^ (n + 1) * am_A0 d +
            ((d : ℝ) - 1) * (M_side i + rhoC d * ∑ k ∈ range n, (rhoC d) ^ k * M_side (i + 1 + k)) := by
          rw [pow_succ']; ring
      _ = (rhoC d) ^ (n + 1) * am_A0 d +
            ((d : ℝ) - 1) * ∑ k ∈ range (n + 1), (rhoC d) ^ k * M_side (i + k) := by
          rw [hsum]

/-- Deleting a single word `p` from `T₁` changes `occMsg` at `u` (`1 ≤ u.length`) by `0` off
ancestors of `p` and by at most `2 * am_A0 d * (rhoC d) ^ (p.length - u.length)` on ancestors. -/
lemma occMsg_erase_single_diff {d : ℕ} (hd : 2 ≤ d) (T₁ T₂ : Finset (List α)) (lam : List α → ℝ)
    (hsub : T₂ ⊆ T₁) (hlam : ∀ w ∈ T₁, 0 ≤ lam w ∧ lam w ≤ lamc d)
    (hbr : ∀ w ∈ T₁, w ≠ [] → (univ.filter (fun c : α => w ++ [c] ∈ T₁)).card ≤ d)
    (p : List α) (hdiff : ∀ w ∈ T₁, w ∉ T₂ → w = p) :
    (∀ u : List α, ¬ (u <+: p) → occMsg T₁ lam u = occMsg T₂ lam u) ∧
    (∀ u : List α, 1 ≤ u.length → u <+: p →
      |occMsg T₁ lam u - occMsg T₂ lam u| ≤ 2 * am_A0 d * (rhoC d) ^ (p.length - u.length)) := by
  have hlam2 : ∀ w ∈ T₂, 0 ≤ lam w ∧ lam w ≤ lamc d := fun w hw => hlam w (hsub hw)
  have hnotpref : ∀ u : List α, ¬ (u <+: p) → occMsg T₁ lam u = occMsg T₂ lam u := by
    intro u hu
    have hsub_eq : subtree T₁ u = subtree T₂ u := by
      ext w
      simp only [subtree, mem_filter]
      constructor
      · rintro ⟨hw1, hpref⟩
        refine ⟨?_, hpref⟩
        by_contra hw2
        exact hu (hdiff w hw1 hw2 ▸ hpref)
      · rintro ⟨hw2, hpref⟩
        exact ⟨hsub hw2, hpref⟩
    unfold occMsg
    rw [hsub_eq]
  refine ⟨hnotpref, ?_⟩
  suffices h_ang : ∀ n : ℕ, ∀ u : List α, 1 ≤ u.length → u <+: p → p.length - u.length = n →
      |am_ang (1 - occMsg T₁ lam u) - am_ang (1 - occMsg T₂ lam u)| ≤
        am_A0 d * (rhoC d) ^ n by
    intro u hu1 hup
    have h1 := occMsg_mem_beta hd T₁ lam hlam u
    have h2 := occMsg_mem_beta hd T₂ lam hlam2 u
    have hβ1 := betaC_lt_one hd
    have hv1 := cs_v_eq (v := 1 - occMsg T₁ lam u) (by linarith [h1.2]) (by linarith [h1.1])
    have hv2 := cs_v_eq (v := 1 - occMsg T₂ lam u) (by linarith [h2.2]) (by linarith [h2.1])
    have ho1 : occMsg T₁ lam u = Real.tanh (am_ang (1 - occMsg T₁ lam u)) ^ 2 := by linarith
    have ho2 : occMsg T₂ lam u = Real.tanh (am_ang (1 - occMsg T₂ lam u)) ^ 2 := by linarith
    rw [ho1, ho2]
    calc |Real.tanh (am_ang (1 - occMsg T₁ lam u)) ^ 2 -
            Real.tanh (am_ang (1 - occMsg T₂ lam u)) ^ 2|
        ≤ 2 * |am_ang (1 - occMsg T₁ lam u) - am_ang (1 - occMsg T₂ lam u)| := cs_tanh_sq_lip _ _
      _ ≤ 2 * (am_A0 d * (rhoC d) ^ (p.length - u.length)) := by
          gcongr; exact h_ang _ u hu1 hup rfl
      _ = 2 * am_A0 d * (rhoC d) ^ (p.length - u.length) := by ring
  intro n
  induction n with
  | zero =>
    intro u _ _ _
    simp only [pow_zero, mul_one]
    have h1 := ang_occMsg_mem hd T₁ lam hlam u
    have h2 := ang_occMsg_mem hd T₂ lam hlam2 u
    rw [abs_le]; constructor <;> linarith
  | succ n ih =>
    intro u hu1 hup hlen
    have hne : u ≠ p := fun h => by rw [h] at hlen; omega
    by_cases huT1 : u ∈ T₁
    · have huT2 : u ∈ T₂ := by
        by_contra h
        exact hne (hdiff u huT1 h)
      rw [occMsg_ang_rec hd T₁ lam hlam u, occMsg_ang_rec hd T₂ lam hlam2 u,
        if_pos huT1, if_pos huT2]
      have hult : u.length < p.length := by omega
      let c₀ : α := p[u.length]'hult
      have huc₀ : u ++ [c₀] <+: p := by
        obtain ⟨r, hr⟩ := hup
        cases r with
        | nil => simp at hr; exact absurd hr hne
        | cons b bs =>
          have hcb : c₀ = b := by
            simp only [c₀, ← hr, List.getElem_append_right (le_refl u.length), Nat.sub_self,
              List.getElem_cons_zero]
          refine ⟨bs, ?_⟩
          rw [hcb, ← hr]; simp
      set K := univ.filter (fun c : α => u ++ [c] ∈ T₁) with hKdef
      have hKcard : K.card ≤ d := hbr u huT1 (List.ne_nil_of_length_pos (by omega))
      have h0_1 : ∀ c ∉ K, am_ang (1 - occMsg T₁ lam (u ++ [c])) = 0 := fun c hc => by
        have hnot : u ++ [c] ∉ T₁ := by simpa [hKdef] using hc
        rw [SCHeat.tree_rec T₁ lam (fun v hv => (hlam v hv).1), if_neg hnot, sub_zero, am_ang_one]
      have h0_2 : ∀ c ∉ K, am_ang (1 - occMsg T₂ lam (u ++ [c])) = 0 := fun c hc => by
        have hnot : u ++ [c] ∉ T₂ := fun h => hc (mem_filter.2 ⟨mem_univ _, hsub h⟩)
        rw [SCHeat.tree_rec T₂ lam (fun v hv => (hlam2 v hv).1), if_neg hnot, sub_zero, am_ang_one]
      have hother : ∀ c : α, c ≠ c₀ →
          am_ang (1 - occMsg T₁ lam (u ++ [c])) = am_ang (1 - occMsg T₂ lam (u ++ [c])) := by
        intro c hc
        have hnp : ¬ (u ++ [c] <+: p) := by
          intro hcp
          have := List.prefix_of_prefix_length_le hcp huc₀ (by simp)
          have heq := this.eq_of_length (by simp)
          exact hc (by simpa using heq)
        rw [hnotpref (u ++ [c]) hnp]
      have hlip := angA_single_lip hd (hlam u huT1).1 (hlam u huT1).2 K hKcard c₀ _ _
        h0_1 h0_2 hother
      have hih := ih (u ++ [c₀]) (by simp) huc₀ (by simp; omega)
      calc |angA (lam u) (fun c => am_ang (1 - occMsg T₁ lam (u ++ [c]))) -
              angA (lam u) (fun c => am_ang (1 - occMsg T₂ lam (u ++ [c])))|
          ≤ rhoC d * |am_ang (1 - occMsg T₁ lam (u ++ [c₀])) -
              am_ang (1 - occMsg T₂ lam (u ++ [c₀]))| := hlip
        _ ≤ rhoC d * (am_A0 d * (rhoC d) ^ n) :=
            mul_le_mul_of_nonneg_left hih (rhoC_pos hd).le
        _ = am_A0 d * (rhoC d) ^ (n + 1) := by rw [pow_succ']; ring
    · have huT2 : u ∉ T₂ := fun h => huT1 (hsub h)
      rw [occMsg_ang_rec hd T₁ lam hlam u, occMsg_ang_rec hd T₂ lam hlam2 u,
        if_neg huT1, if_neg huT2, sub_self, abs_zero]
      exact mul_nonneg (cs_A0_pos hd).le (pow_nonneg (rhoC_pos hd).le _)

end heatTreeLemmas

/-! ## Section 3: Path/slot-word mechanics, batch-tree geometry, and `BatchTreeSpec` -/

section batchGeom

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ### 3.1 Slot-word and `ipath` basics -/

lemma getLastD_congr_dflt {α : Type*} {l : List α} (hne : l ≠ []) (d₁ d₂ : α) :
    l.getLastD d₁ = l.getLastD d₂ := by
  rw [List.getLastD_eq_getLast?, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]; rfl

lemma getLastD_mem {α : Type*} {l : List α} (hne : l ≠ []) (dflt : α) :
    l.getLastD dflt ∈ l := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]
  exact List.getLast_mem hne

lemma slotStep_slot (d : ℕ) (sl : Walks.SlotLabel G d) {y u : V} (h : G.Adj y u) :
    slotStep G d sl y (sl.slot y u) = u := by
  have hex : ∃ u', G.Adj y u' ∧ sl.slot y u' = sl.slot y u := ⟨u, h, rfl⟩
  unfold slotStep
  rw [dif_pos hex]
  exact sl.inj (Classical.choose_spec hex).1 h (Classical.choose_spec hex).2

lemma wlab_nil (d : ℕ) (sl : Walks.SlotLabel G d) (r : V) : wlab G d sl r [] = r := rfl

lemma wlab_cons (d : ℕ) (sl : Walks.SlotLabel G d) (r : V) (i : Fin (d + 1)) (z : Wd d) :
    wlab G d sl r (i :: z) = wlab G d sl (slotStep G d sl r i) z := rfl

lemma wlab_append (d : ℕ) (sl : Walks.SlotLabel G d) (r : V) (z₁ z₂ : Wd d) :
    wlab G d sl r (z₁ ++ z₂) = wlab G d sl (wlab G d sl r z₁) z₂ :=
  List.foldl_append

lemma pword_singleton (d : ℕ) (sl : Walks.SlotLabel G d) (r : V) : pword G d sl [r] = [] := rfl

lemma pword_cons_cons (d : ℕ) (sl : Walks.SlotLabel G d) (a b : V) (t : List V) :
    pword G d sl (a :: b :: t) = sl.slot a b :: pword G d sl (b :: t) := rfl

lemma pword_append_singleton (d : ℕ) (sl : Walks.SlotLabel G d) {γ : List V} (hγ : γ ≠ [])
    (r u : V) :
    pword G d sl (γ ++ [u]) = pword G d sl γ ++ [sl.slot (γ.getLastD r) u] := by
  induction γ with
  | nil => exact absurd rfl hγ
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' =>
      change sl.slot a b :: pword G d sl ((b :: t') ++ [u]) =
        sl.slot a b :: (pword G d sl (b :: t') ++ [sl.slot ((a :: b :: t').getLastD r) u])
      rw [ih (List.cons_ne_nil b t')]
      simp

lemma pword_length (d : ℕ) (sl : Walks.SlotLabel G d) {γ : List V} (hγ : γ ≠ []) :
    (pword G d sl γ).length = γ.length - 1 := by
  cases γ with
  | nil => exact absurd rfl hγ
  | cons a t => simp [pword, List.length_zip]

lemma pword_dropLast (d : ℕ) (sl : Walks.SlotLabel G d) {γ : List V} (hγ : 2 ≤ γ.length) :
    pword G d sl γ.dropLast = (pword G d sl γ).dropLast := by
  have hne : γ ≠ [] := by intro h; rw [h] at hγ; simp at hγ
  have hdl : γ.dropLast ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  conv_rhs => rw [← List.dropLast_append_getLast hne]
  rw [pword_append_singleton G d sl hdl (γ.getLast hne) (γ.getLast hne), List.dropLast_concat]

lemma pword_take (d : ℕ) (sl : Walks.SlotLabel G d) :
    ∀ (γ : List V) (k : ℕ), k < γ.length →
      (pword G d sl γ).take k = pword G d sl (γ.take (k + 1)) := by
  intro γ
  induction γ with
  | nil => intro k hk; simp at hk
  | cons a t ih =>
    intro k hk
    cases t with
    | nil =>
      have hk0 : k = 0 := by simp at hk; omega
      subst hk0; simp [pword]
    | cons b t' =>
      cases k with
      | zero => simp [pword]
      | succ k' =>
        simp only [pword_cons_cons, List.take_succ_cons]
        congr 1
        exact ih k' (by simp at hk ⊢; omega)

lemma wlab_pword (d : ℕ) (sl : Walks.SlotLabel G d) :
    ∀ {γ : List V} {r : V}, γ.head? = some r → γ.IsChain G.Adj →
      wlab G d sl r (pword G d sl γ) = γ.getLastD r := by
  intro γ
  induction γ with
  | nil => intro _ h; simp at h
  | cons a t ih =>
    intro r hhd hch
    simp only [List.head?_cons, Option.some.injEq] at hhd
    subst hhd
    cases t with
    | nil => rfl
    | cons b t' =>
      obtain ⟨hab, ht⟩ := List.isChain_cons_cons.1 hch
      rw [pword_cons_cons, wlab_cons, slotStep_slot G d sl hab, ih rfl ht]
      simp [List.getLast?_eq_some_getLast (List.cons_ne_nil b t')]

lemma wlab_take_pword (d : ℕ) (sl : Walks.SlotLabel G d) {γ : List V} {r : V}
    (hhd : γ.head? = some r) (hch : γ.IsChain G.Adj) {k : ℕ} (hk : k < γ.length) :
    wlab G d sl r ((pword G d sl γ).take k) = γ[k]'hk := by
  rw [pword_take G d sl γ k hk]
  have h1 : (γ.take (k + 1)).head? = some r := by
    cases γ with
    | nil => simp at hk
    | cons a t => simpa using hhd
  have h2 : (γ.take (k + 1)).IsChain G.Adj := (List.isChain_append.1 (by
    rwa [List.take_append_drop (k + 1) γ])).1
  rw [wlab_pword G d sl h1 h2]
  have hlen : (γ.take (k + 1)).length = k + 1 := by simp [Nat.min_eq_left (by omega : k + 1 ≤ γ.length)]
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, hlen]
  simp [List.getElem?_eq_getElem (by omega : k < (γ.take (k + 1)).length)]

lemma pword_inj (d : ℕ) (sl : Walks.SlotLabel G d) :
    ∀ {γ₁ γ₂ : List V} {r : V}, γ₁.head? = some r → γ₂.head? = some r →
      γ₁.IsChain G.Adj → γ₂.IsChain G.Adj →
      pword G d sl γ₁ = pword G d sl γ₂ → γ₁ = γ₂ := by
  intro γ₁
  induction γ₁ with
  | nil => intro _ _ h; simp at h
  | cons a t₁ ih =>
    intro γ₂ r h1 h2 hc1 hc2 hp
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    cases γ₂ with
    | nil => simp at h2
    | cons a₂ t₂ =>
      simp only [List.head?_cons, Option.some.injEq] at h2
      subst h2
      cases t₁ with
      | nil =>
        cases t₂ with
        | nil => rfl
        | cons b₂ t₂' => simp [pword_singleton, pword_cons_cons] at hp
      | cons b₁ t₁' =>
        cases t₂ with
        | nil => simp [pword_singleton, pword_cons_cons] at hp
        | cons b₂ t₂' =>
          simp only [pword_cons_cons, List.cons.injEq] at hp
          obtain ⟨hab1, ht1⟩ := List.isChain_cons_cons.1 hc1
          obtain ⟨hab2, ht2⟩ := List.isChain_cons_cons.1 hc2
          have hb : b₁ = b₂ := sl.inj hab1 hab2 hp.1
          subst hb
          rw [ih rfl rfl ht1 ht2 hp.2]

lemma mem_ipath {I : Finset V} {r : V} {γ : List V} :
    γ ∈ ipath G I r ↔
      (γ.head? = some r ∧ γ.Nodup ∧ γ.IsChain G.Adj) ∧ ∀ y ∈ γ, y ∈ I := by
  simp [ipath, Walks.mem_pfrom]

lemma ne_nil_of_mem_ipath {I : Finset V} {r : V} {γ : List V} (h : γ ∈ ipath G I r) :
    γ ≠ [] :=
  Walks.ne_nil_of_head ((mem_ipath G).1 h).1.1

lemma getLastD_mem_of_mem_ipath {I : Finset V} {r : V} {γ : List V} (h : γ ∈ ipath G I r) :
    γ.getLastD r ∈ γ := by
  have hne := ne_nil_of_mem_ipath G h
  exact List.mem_of_getLast? ((Walks.getLastD_eq_iff hne).1 rfl)

lemma getLastD_mem_I {I : Finset V} {r : V} {γ : List V} (h : γ ∈ ipath G I r) :
    γ.getLastD r ∈ I :=
  ((mem_ipath G).1 h).2 _ (getLastD_mem_of_mem_ipath G h)

lemma prefix_mem_ipath {I : Finset V} {r : V} {γ γ₀ : List V}
    (hγ : γ ∈ ipath G I r) (hpre : γ₀ <+: γ) (hne : γ₀ ≠ []) : γ₀ ∈ ipath G I r := by
  obtain ⟨⟨hhd, hnd, hch⟩, hall⟩ := (mem_ipath G).1 hγ
  obtain ⟨s, rfl⟩ := hpre
  rw [mem_ipath]
  refine ⟨⟨?_, (List.nodup_append.1 hnd).1, (List.isChain_append.1 hch).1⟩,
    fun y hy => hall y (List.mem_append_left s hy)⟩
  cases γ₀ with
  | nil => exact absurd rfl hne
  | cons a t => simpa using hhd

lemma singleton_mem_ipath {I : Finset V} {r : V} (hr : r ∈ I) : [r] ∈ ipath G I r := by
  rw [mem_ipath]
  exact ⟨⟨rfl, List.nodup_singleton r, List.isChain_singleton r⟩, by simpa using hr⟩

lemma append_mem_ipath {I : Finset V} {r u : V} {γ : List V}
    (hγ : γ ∈ ipath G I r) (huI : u ∈ I) (hu : u ∉ γ) (hadj : G.Adj (γ.getLastD r) u) :
    γ ++ [u] ∈ ipath G I r := by
  obtain ⟨⟨hhd, hnd, hch⟩, hall⟩ := (mem_ipath G).1 hγ
  have hne := Walks.ne_nil_of_head hhd
  rw [mem_ipath]
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · cases γ with
    | nil => exact absurd rfl hne
    | cons a t => simpa using hhd
  · rw [List.nodup_append]
    exact ⟨hnd, List.nodup_singleton u, fun a ha b hb => by
      simp only [List.mem_singleton] at hb; subst hb; intro h; exact hu (h ▸ ha)⟩
  · rw [List.isChain_append]
    refine ⟨hch, List.isChain_singleton u, fun a ha b hb => ?_⟩
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb; subst hb
    have ha' : a = γ.getLastD r := ((Walks.getLastD_eq_iff hne).2 (Option.mem_def.1 ha)).symm
    rw [ha']; exact hadj
  · intro y hy
    rcases List.mem_append.1 hy with hy | hy
    · exact hall y hy
    · simp only [List.mem_singleton] at hy; exact hy ▸ huI

lemma cons_mem_ipath {I : Finset V} {r₁ r₂ : V} {γ : List V}
    (hγ : γ ∈ ipath G I r₂) (hr₁ : r₁ ∈ I) (hr₁_not : r₁ ∉ γ) (hadj : G.Adj r₁ r₂) :
    r₁ :: γ ∈ ipath G I r₁ := by
  obtain ⟨⟨hhd, hnd, hch⟩, hall⟩ := (mem_ipath G).1 hγ
  rw [mem_ipath]
  refine ⟨⟨rfl, List.nodup_cons.2 ⟨hr₁_not, hnd⟩, ?_⟩, fun y hy => ?_⟩
  · cases γ with
    | nil => simp at hhd
    | cons a t =>
      simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
      exact List.isChain_cons_cons.2 ⟨hadj, hch⟩
  · rcases List.mem_cons.1 hy with rfl | hy
    · exact hr₁
    · exact hall y hy

lemma reverse_mem_ipath {I : Finset V} {r : V} {γ : List V} (hγ : γ ∈ ipath G I r) :
    γ.reverse ∈ ipath G I (γ.getLastD r) := by
  obtain ⟨⟨hhd, hnd, hch⟩, hall⟩ := (mem_ipath G).1 hγ
  have hne := Walks.ne_nil_of_head hhd
  rw [mem_ipath]
  refine ⟨⟨?_, List.nodup_reverse.2 hnd, ?_⟩, fun y hy => hall y (List.mem_reverse.1 hy)⟩
  · rw [List.head?_reverse, (Walks.getLastD_eq_iff hne).1 rfl]
  · rw [List.isChain_reverse]
    exact hch.imp (fun _ _ h => h.symm)

lemma mem_freeS_iff (d : ℕ) (sl : Walks.SlotLabel G d) (lam : V → ℝ) (I : Finset V) (r : V)
    (σ : V → Bool) (z : Wd d) :
    z ∈ freeS G d sl lam I r σ ↔
      ∃ γ ∈ ipath G I r, (0 < lam (γ.getLastD r) ∧
        ∀ y, G.Adj (γ.getLastD r) y → y ∉ I → σ y = false) ∧ pword G d sl γ = z := by
  simp [freeS, and_assoc]

/-! ### 3.2 `TreeReg` gluing and re-rooting -/

/-- Re-rooting a `TreeReg` across a single edge in `I`. -/
lemma treeReg_reroot_adj {d : ℕ} {lamLo : ℝ} {lam : V → ℝ} {I : Finset V} {r r' : V}
    (hT : TreeReg G d lamLo lam I r) (hr' : r' ∈ I) (hadj : G.Adj r r') :
    TreeReg G d lamLo lam I r' := by
  have hpair : [r, r'] ∈ ipath G I r :=
    append_mem_ipath G (singleton_mem_ipath G hT.root_mem) hr'
      (by simp [G.ne_of_adj hadj.symm]) (by simpa using hadj)
  have hsplit_r : ∀ γ ∈ ipath G I r', r ∈ γ → ∃ b : List V, γ = r' :: r :: b ∧ r :: b ∈ ipath G I r := by
    intro γ hγ hrγ
    obtain ⟨⟨hhd, hnd, hch⟩, hall⟩ := (mem_ipath G).1 hγ
    obtain ⟨l₁, l₂, heq⟩ := List.append_of_mem hrγ
    have hl₁_ne : l₁ ++ [r] ≠ [] := by simp
    have hpre : l₁ ++ [r] ∈ ipath G I r' :=
      prefix_mem_ipath G hγ ⟨l₂, by simpa [List.append_assoc] using heq.symm⟩ hl₁_ne
    have hrev : (l₁ ++ [r]).reverse ∈ ipath G I r := by
      have h := reverse_mem_ipath G hpre
      simpa using h
    have hrev_last : (l₁ ++ [r]).reverse.getLastD r = r' := by
      have hne_rev : (l₁ ++ [r]).reverse ≠ [] := by simp
      have hhd_pre := ((mem_ipath G).1 hpre).1.1
      rw [Walks.getLastD_eq_iff hne_rev, List.getLast?_reverse]
      exact hhd_pre
    have hrev_eq : (l₁ ++ [r]).reverse = [r, r'] :=
      hT.uniq _ hrev [r, r'] hpair (by simpa using hrev_last)
    have hl₁r : l₁ ++ [r] = [r', r] := by
      have := congrArg List.reverse hrev_eq
      simpa using this
    have hl₁ : l₁ = [r'] := List.append_inj_left' (show l₁ ++ [r] = [r'] ++ [r] from hl₁r) rfl
    subst hl₁
    refine ⟨l₂, by simpa using heq, ?_⟩
    rw [mem_ipath]
    have hγ' : r' :: r :: l₂ = γ := by simpa using heq.symm
    rw [← hγ'] at hnd hch hall
    exact ⟨⟨rfl, (List.nodup_cons.1 hnd).2, (List.isChain_cons_cons.1 hch).2⟩,
      fun y hy => hall y (List.mem_cons_of_mem _ hy)⟩
  refine
    { root_mem := hr'
      lam_ok := hT.lam_ok
      conn := fun y hy => ?_
      uniq := fun γ₁ hγ₁ γ₂ hγ₂ hlast => ?_ }
  · obtain ⟨γ, hγ, hylast⟩ := hT.conn y hy
    by_cases hr'γ : r' ∈ γ
    · obtain ⟨l₁, l₂, heq⟩ := List.append_of_mem hr'γ
      have hpre : l₁ ++ [r'] ∈ ipath G I r :=
        prefix_mem_ipath G hγ ⟨l₂, by simpa [List.append_assoc] using heq.symm⟩ (by simp)
      have hpre_eq : l₁ ++ [r'] = [r, r'] := hT.uniq _ hpre [r, r'] hpair (by simp)
      have hl₁ : l₁ = [r] := List.append_inj_left' hpre_eq rfl
      subst hl₁
      obtain ⟨⟨_, hnd, hch⟩, hall⟩ := (mem_ipath G).1 hγ
      have hγ' : r :: r' :: l₂ = γ := by simpa using heq.symm
      rw [← hγ'] at hnd hch hall hylast
      refine ⟨r' :: l₂, (mem_ipath G).2 ⟨⟨rfl, (List.nodup_cons.1 hnd).2,
        (List.isChain_cons_cons.1 hch).2⟩, fun w hw => hall w (List.mem_cons_of_mem _ hw)⟩, ?_⟩
      rw [getLastD_congr_dflt (List.cons_ne_nil r' l₂) r' r]
      simpa using hylast
    · refine ⟨r' :: γ, cons_mem_ipath G hγ hr' hr'γ hadj.symm, ?_⟩
      have hne := ne_nil_of_mem_ipath G hγ
      rw [List.getLastD_eq_getLast?, List.getLast?_cons_of_ne_nil hne, ← List.getLastD_eq_getLast?,
        getLastD_congr_dflt hne r' r]
      exact hylast
  · by_cases h1 : r ∈ γ₁ <;> by_cases h2 : r ∈ γ₂
    · obtain ⟨b₁, rfl, hb₁⟩ := hsplit_r γ₁ hγ₁ h1
      obtain ⟨b₂, rfl, hb₂⟩ := hsplit_r γ₂ hγ₂ h2
      have hlast' : (r :: b₁).getLastD r = (r :: b₂).getLastD r := by
        rw [getLastD_congr_dflt (List.cons_ne_nil r b₁) r r',
          getLastD_congr_dflt (List.cons_ne_nil r b₂) r r']
        simpa [List.getLastD_eq_getLast?, List.getLast?_cons_cons] using hlast
      have heq := hT.uniq _ hb₁ _ hb₂ hlast'
      rw [heq]
    · obtain ⟨b₁, rfl, hb₁⟩ := hsplit_r γ₁ hγ₁ h1
      have hγ₂' : r :: γ₂ ∈ ipath G I r := cons_mem_ipath G hγ₂ hT.root_mem h2 hadj
      have hne2 := ne_nil_of_mem_ipath G hγ₂
      have hlast' : (r :: b₁).getLastD r = (r :: γ₂).getLastD r := by
        rw [List.getLastD_eq_getLast?, List.getLastD_eq_getLast?, List.getLast?_cons_of_ne_nil hne2,
          ← List.getLastD_eq_getLast?, ← List.getLastD_eq_getLast?,
          getLastD_congr_dflt (List.cons_ne_nil r b₁) r r', getLastD_congr_dflt hne2 r r']
        simpa [List.getLastD_eq_getLast?, List.getLast?_cons_cons] using hlast
      have heq := hT.uniq _ hb₁ _ hγ₂' hlast'
      have hb₁_eq : b₁ = γ₂ := List.cons.inj heq |>.2
      have hr'_in_γ₂ : r' ∈ γ₂ := List.mem_of_head? ((mem_ipath G).1 hγ₂).1.1
      have hnd1 := ((mem_ipath G).1 hγ₁).1.2.1
      have : r' ∉ r :: b₁ := (List.nodup_cons.1 hnd1).1
      exact absurd (List.mem_cons_of_mem _ (hb₁_eq ▸ hr'_in_γ₂)) this
    · obtain ⟨b₂, rfl, hb₂⟩ := hsplit_r γ₂ hγ₂ h2
      have hγ₁' : r :: γ₁ ∈ ipath G I r := cons_mem_ipath G hγ₁ hT.root_mem h1 hadj
      have hne1 := ne_nil_of_mem_ipath G hγ₁
      have hlast' : (r :: γ₁).getLastD r = (r :: b₂).getLastD r := by
        rw [List.getLastD_eq_getLast?, List.getLastD_eq_getLast?, List.getLast?_cons_of_ne_nil hne1,
          ← List.getLastD_eq_getLast?, ← List.getLastD_eq_getLast?,
          getLastD_congr_dflt hne1 r r', getLastD_congr_dflt (List.cons_ne_nil r b₂) r r']
        simpa [List.getLastD_eq_getLast?, List.getLast?_cons_cons] using hlast
      have heq := hT.uniq _ hγ₁' _ hb₂ hlast'
      have hb₂_eq : γ₁ = b₂ := List.cons.inj heq |>.2
      have hr'_in_γ₁ : r' ∈ γ₁ := List.mem_of_head? ((mem_ipath G).1 hγ₁).1.1
      have hnd2 := ((mem_ipath G).1 hγ₂).1.2.1
      have : r' ∉ r :: b₂ := (List.nodup_cons.1 hnd2).1
      exact absurd (List.mem_cons_of_mem _ (hb₂_eq ▸ hr'_in_γ₁)) this
    · have hγ₁' : r :: γ₁ ∈ ipath G I r := cons_mem_ipath G hγ₁ hT.root_mem h1 hadj
      have hγ₂' : r :: γ₂ ∈ ipath G I r := cons_mem_ipath G hγ₂ hT.root_mem h2 hadj
      have hne1 := ne_nil_of_mem_ipath G hγ₁
      have hne2 := ne_nil_of_mem_ipath G hγ₂
      have hlast' : (r :: γ₁).getLastD r = (r :: γ₂).getLastD r := by
        rw [List.getLastD_eq_getLast?, List.getLast?_cons_of_ne_nil hne1,
          List.getLastD_eq_getLast?, List.getLast?_cons_of_ne_nil hne2,
          ← List.getLastD_eq_getLast?, ← List.getLastD_eq_getLast?,
          getLastD_congr_dflt hne1 r r', getLastD_congr_dflt hne2 r r']
        exact hlast
      exact (List.cons.inj (hT.uniq _ hγ₁' _ hγ₂' hlast')).2

/-- Re-rooting a `TreeReg` to any vertex in `I`. -/
lemma treeReg_reroot {d : ℕ} {lamLo : ℝ} {lam : V → ℝ} {I : Finset V} {r r' : V}
    (hT : TreeReg G d lamLo lam I r) (hr' : r' ∈ I) :
    TreeReg G d lamLo lam I r' := by
  obtain ⟨γ, hγ, hlast⟩ := hT.conn r' hr'
  obtain ⟨⟨hhd, _, hch⟩, hall⟩ := (mem_ipath G).1 hγ
  suffices h : ∀ γ : List V, ∀ r, TreeReg G d lamLo lam I r →
      γ.head? = some r → γ.IsChain G.Adj → (∀ y ∈ γ, y ∈ I) → γ.getLastD r = r' →
      TreeReg G d lamLo lam I r' from h γ r hT hhd hch hall hlast
  intro γ
  induction γ with
  | nil => intro _ _ hhd; simp at hhd
  | cons a t ih =>
    intro r hT hhd hch hall hlast
    simp only [List.head?_cons, Option.some.injEq] at hhd; rcases hhd.symm with rfl
    cases t with
    | nil =>
      simp only [List.getLastD_eq_getLast?, List.getLast?_singleton, Option.getD_some] at hlast
      subst hlast; exact hT
    | cons b t' =>
      obtain ⟨hab, ht⟩ := List.isChain_cons_cons.1 hch
      have hbI : b ∈ I := hall b (by simp)
      have hTb : TreeReg G d lamLo lam I b := treeReg_reroot_adj G hT hbI hab
      have hlast' : (b :: t').getLastD b = r' := by
        rw [getLastD_congr_dflt (List.cons_ne_nil b t') b r]
        simpa [List.getLastD_eq_getLast?, List.getLast?_cons_cons] using hlast
      exact ih b hTb rfl ht (fun y hy => hall y (List.mem_cons_of_mem _ hy)) hlast'

/-- Gluing two disjoint `TreeReg`s connected by a single bridge edge `r₁ — r₂`. -/
lemma treeReg_union_bridge {d : ℕ} {lamLo : ℝ} {lam : V → ℝ} {I₁ I₂ : Finset V} {r₁ r₂ : V}
    (hdisj : Disjoint I₁ I₂) (hT₁ : TreeReg G d lamLo lam I₁ r₁)
    (hT₂ : TreeReg G d lamLo lam I₂ r₂) (hadj : G.Adj r₁ r₂)
    (hbr : ∀ a ∈ I₁, ∀ b ∈ I₂, G.Adj a b → a = r₁ ∧ b = r₂) :
    TreeReg G d lamLo lam (I₁ ∪ I₂) r₂ := by
  -- Any simple path in `I₁ ∪ I₂` starting at `r₂` either stays in `I₂`, or is `r₂ :: γ₁` (`γ₁` in `I₁`).
  have hchar : ∀ γ ∈ ipath G (I₁ ∪ I₂) r₂,
      γ ∈ ipath G I₂ r₂ ∨ ∃ γ₁ ∈ ipath G I₁ r₁, γ = r₂ :: γ₁ := by
    intro γ hγ
    obtain ⟨⟨hhd, hnd, hch⟩, hall⟩ := (mem_ipath G).1 hγ
    by_cases hI₂ : ∀ y ∈ γ, y ∈ I₂
    · exact Or.inl ((mem_ipath G).2 ⟨⟨hhd, hnd, hch⟩, hI₂⟩)
    · right
      cases γ with
      | nil => simp at hhd
      | cons a t =>
        simp only [List.head?_cons, Option.some.injEq] at hhd; rcases hhd.symm with rfl
        cases t with
        | nil =>
          exfalso; apply hI₂; intro y hy; simp at hy; subst hy; exact hT₂.root_mem
        | cons b t' =>
          have hcons_all : ∀ k (hk : k < (b :: t').length), (b :: t')[k] ∈ I₁ := by
            -- First show `b ∈ I₁` (otherwise the first vertex in `I₁` would have a predecessor in `I₂` ≠ `r₂`, impossible).
            have hbI₁ : b ∈ I₁ := by
              by_contra hbnot
              have hbI₂ : b ∈ I₂ := by
                rcases mem_union.1 (hall b (by simp)) with h | h
                · exact absurd h hbnot
                · exact h
              have hex : ∃ j : ℕ, ∃ hj : j < (r₂ :: b :: t').length, (r₂ :: b :: t')[j] ∈ I₁ := by
                push Not at hI₂
                obtain ⟨y, hyγ, hy2⟩ := hI₂
                obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hyγ
                rcases mem_union.1 (hall _ hyγ) with h1 | h2
                · exact ⟨j, hj, h1⟩
                · exact absurd h2 hy2
              set j₀ := Nat.find hex with hj0def
              have hj₀_spec := Nat.find_spec hex
              rw [← hj0def] at hj₀_spec
              obtain ⟨hj₀_lt, hj₀_I1⟩ := hj₀_spec
              have hj₀_ge2 : 2 ≤ j₀ := by
                by_contra hlt
                have hlt2 : j₀ < 2 := by omega
                interval_cases j₀
                · simp only [List.getElem_cons_zero] at hj₀_I1
                  exact Finset.disjoint_left.1 hdisj hj₀_I1 hT₂.root_mem
                · simp only [List.getElem_cons_succ, List.getElem_cons_zero] at hj₀_I1
                  exact hbnot hj₀_I1
              have hprev_lt : j₀ - 1 < (r₂ :: b :: t').length := by omega
              have hprev_notI1 : (r₂ :: b :: t')[j₀ - 1] ∉ I₁ := by
                intro hmem
                have hle := Nat.find_min' hex ⟨hprev_lt, hmem⟩
                omega
              have hprev_I2 : (r₂ :: b :: t')[j₀ - 1] ∈ I₂ := by
                rcases mem_union.1 (hall _ (List.getElem_mem hprev_lt)) with h1 | h2
                · exact absurd h1 hprev_notI1
                · exact h2
              have hadj_step : G.Adj (r₂ :: b :: t')[j₀ - 1] (r₂ :: b :: t')[j₀] := by
                have hstep := List.isChain_iff_getElem.1 hch (j₀ - 1) (by omega)
                have hidx_eq : (r₂ :: b :: t')[j₀ - 1 + 1]'(by omega) = (r₂ :: b :: t')[j₀]'hj₀_lt := by
                  congr 1; omega
                rwa [hidx_eq] at hstep
              have hr₂_eq := (hbr _ hj₀_I1 _ hprev_I2 hadj_step.symm).2
              have hinj := (List.nodup_iff_injective_getElem.1 hnd)
                (a₁ := ⟨j₀ - 1, hprev_lt⟩) (a₂ := ⟨0, by simp⟩) (by simpa using hr₂_eq)
              have : j₀ - 1 = 0 := congrArg Fin.val hinj
              omega
            -- Now prove by induction on `k` that `(b :: t')[k] ∈ I₁` (cannot return to `I₂` because `r₂` is already at index 0!).
            intro k
            induction k with
            | zero => intro _; simpa using hbI₁
            | succ m ih =>
              intro hm
              have hm_prev : (b :: t')[m] ∈ I₁ := ih (by omega)
              by_contra hnot1
              have hI2 : (b :: t')[m + 1] ∈ I₂ := by
                rcases mem_union.1 (hall _ (List.mem_cons_of_mem _ (List.getElem_mem hm))) with h1 | h2
                · exact absurd h1 hnot1
                · exact h2
              have hadj_m : G.Adj (b :: t')[m] (b :: t')[m + 1] :=
                List.isChain_iff_getElem.1 (List.isChain_cons_cons.1 hch).2 m hm
              have heq_r2 := (hbr _ hm_prev _ hI2 hadj_m).2
              have hr2_not : r₂ ∉ b :: t' := (List.nodup_cons.1 hnd).1
              exact hr2_not (heq_r2 ▸ List.getElem_mem hm)
          have hb_eq : b = r₁ := by
            have hadj0 : G.Adj r₂ b := (List.isChain_cons_cons.1 hch).1
            exact (hbr b (hcons_all 0 (by simp)) r₂ hT₂.root_mem hadj0.symm).1
          rcases hb_eq.symm with rfl
          refine ⟨r₁ :: t', (mem_ipath G).2 ⟨⟨rfl, (List.nodup_cons.1 hnd).2,
            (List.isChain_cons_cons.1 hch).2⟩, fun y hy => ?_⟩, rfl⟩
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hy
          exact hcons_all k hk
  refine
    { root_mem := mem_union_right _ hT₂.root_mem
      lam_ok := fun y hy => by
        rcases mem_union.1 hy with h | h
        · exact hT₁.lam_ok y h
        · exact hT₂.lam_ok y h
      conn := fun y hy => ?_
      uniq := fun γ₁ hγ₁ γ₂ hγ₂ hlast => ?_ }
  · rcases mem_union.1 hy with hy1 | hy2
    · obtain ⟨γ₁, hγ₁, hlast⟩ := hT₁.conn y hy1
      have hr2_not : r₂ ∉ γ₁ := fun h =>
        Finset.disjoint_left.1 hdisj (((mem_ipath G).1 hγ₁).2 _ h) hT₂.root_mem
      have hγ₁' : γ₁ ∈ ipath G (I₁ ∪ I₂) r₁ :=
        (mem_ipath G).2 ⟨((mem_ipath G).1 hγ₁).1, fun w hw => mem_union_left _ (((mem_ipath G).1 hγ₁).2 w hw)⟩
      refine ⟨r₂ :: γ₁, cons_mem_ipath G hγ₁' (mem_union_right _ hT₂.root_mem) hr2_not hadj.symm, ?_⟩
      have hne := ne_nil_of_mem_ipath G hγ₁
      rw [List.getLastD_eq_getLast?, List.getLast?_cons_of_ne_nil hne, ← List.getLastD_eq_getLast?,
        getLastD_congr_dflt hne r₂ r₁]
      exact hlast
    · obtain ⟨γ₂, hγ₂, hlast⟩ := hT₂.conn y hy2
      exact ⟨γ₂, (mem_ipath G).2 ⟨((mem_ipath G).1 hγ₂).1,
        fun w hw => mem_union_right _ (((mem_ipath G).1 hγ₂).2 w hw)⟩, hlast⟩
  · rcases hchar γ₁ hγ₁ with h1 | ⟨α₁, hα₁, rfl⟩ <;> rcases hchar γ₂ hγ₂ with h2 | ⟨α₂, hα₂, rfl⟩
    · exact hT₂.uniq γ₁ h1 γ₂ h2 hlast
    · exfalso
      have hm1 : γ₁.getLastD r₂ ∈ I₂ := getLastD_mem_I G h1
      have hne2 := ne_nil_of_mem_ipath G hα₂
      have hm2 : (r₂ :: α₂).getLastD r₂ ∈ I₁ := by
        have h := getLastD_mem_I G hα₂
        rw [List.getLastD_eq_getLast?, List.getLast?_cons_of_ne_nil hne2, ← List.getLastD_eq_getLast?,
          getLastD_congr_dflt hne2 r₂ r₁]
        exact h
      exact Finset.disjoint_left.1 hdisj hm2 (hlast ▸ hm1)
    · exfalso
      have hm2 : γ₂.getLastD r₂ ∈ I₂ := getLastD_mem_I G h2
      have hne1 := ne_nil_of_mem_ipath G hα₁
      have hm1 : (r₂ :: α₁).getLastD r₂ ∈ I₁ := by
        have h := getLastD_mem_I G hα₁
        rw [List.getLastD_eq_getLast?, List.getLast?_cons_of_ne_nil hne1, ← List.getLastD_eq_getLast?,
          getLastD_congr_dflt hne1 r₂ r₁]
        exact h
      exact Finset.disjoint_left.1 hdisj hm1 (hlast.symm ▸ hm2)
    · have hne1 := ne_nil_of_mem_ipath G hα₁
      have hne2 := ne_nil_of_mem_ipath G hα₂
      have hlast' : α₁.getLastD r₁ = α₂.getLastD r₁ := by
        rw [List.getLastD_eq_getLast?, List.getLast?_cons_of_ne_nil hne1,
          List.getLastD_eq_getLast?, List.getLast?_cons_of_ne_nil hne2] at hlast
        simpa [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne1,
          List.getLast?_eq_some_getLast hne2] using hlast
      rw [hT₁.uniq α₁ hα₁ α₂ hα₂ hlast']

/-! ### 3.3 Contiguity and bounds of `batches`, `batAt`, `parSet`, `Rsc` -/

/-- Consecutive non-empty batches tiling `[a, b)` (`batches.md:14`). -/
def Contig (a b : ℕ) : List Bat → Prop
  | [] => a = b
  | B :: L => B.start = a ∧ 1 ≤ B.len ∧ Contig (B.start + B.len) b L

lemma Contig.append {a b c : ℕ} {L₁ L₂ : List Bat}
    (h1 : Contig a b L₁) (h2 : Contig b c L₂) : Contig a c (L₁ ++ L₂) := by
  induction L₁ generalizing a with
  | nil => simp only [Contig] at h1; simpa [h1] using h2
  | cons B L ih => exact ⟨h1.1, h1.2.1, ih h1.2.2⟩

lemma Contig.head_start {a b : ℕ} {L : List Bat} (h : Contig a b L) (hne : 0 < L.length) :
    L[0].start = a := by
  cases L with
  | nil => simp at hne
  | cons B L' => exact h.1

lemma Contig.len_pos {a b : ℕ} {L : List Bat} (h : Contig a b L) :
    ∀ i (hi : i < L.length), 1 ≤ L[i].len := by
  induction L generalizing a with
  | nil => intro i hi; simp at hi
  | cons B L' ih =>
    intro i hi
    cases i with
    | zero => exact h.2.1
    | succ i' => exact ih h.2.2 i' (by simpa using hi)

lemma Contig.step {a b : ℕ} {L : List Bat} (h : Contig a b L) :
    ∀ i (hi : i + 1 < L.length), L[i].start + L[i].len = L[i + 1].start := by
  induction L generalizing a with
  | nil => intro i hi; simp at hi
  | cons B L' ih =>
    intro i hi
    cases i with
    | zero => simpa using (h.2.2.head_start (by simpa using hi)).symm
    | succ i' => exact ih h.2.2 i' (by simpa using hi)

lemma Contig.last_end {a b : ℕ} {L : List Bat} (h : Contig a b L) (hne : 0 < L.length) :
    L[L.length - 1].start + L[L.length - 1].len = b := by
  induction L generalizing a with
  | nil => simp at hne
  | cons B L' ih =>
    cases L' with
    | nil => exact h.2.2
    | cons B2 L'' => exact ih h.2.2 (by simp)

lemma Contig.mono_start {a b : ℕ} {L : List Bat} (h : Contig a b L) :
    ∀ {i j : ℕ} (hi : i < L.length) (hj : j < L.length), i ≤ j → L[i].start ≤ L[j].start := by
  intro i j hi hj hij
  induction j with
  | zero =>
    have : i = 0 := by omega
    subst this; exact le_rfl
  | succ j' ih =>
    rcases hij.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have hj' : j' < L.length := by omega
      have hstep := h.step j' hj
      have := ih hj' (by omega)
      omega

lemma Contig.end_le {a b : ℕ} {L : List Bat} (h : Contig a b L) {i : ℕ} (hi : i < L.length) :
    L[i].start + L[i].len ≤ b := by
  have hlast := h.last_end (by omega)
  by_cases heq : i = L.length - 1
  · subst heq; exact le_of_eq hlast
  · have hi1 : i + 1 < L.length := by omega
    rw [h.step i hi1]
    have hm := h.mono_start hi1 (by omega : L.length - 1 < L.length) (by omega)
    omega

lemma blkStart_zero {K NB : ℕ} (θ : RPar K NB) : blkStart θ 0 = 0 := by
  unfold blkStart; simp

lemma blkStart_succ {K NB : ℕ} (θ : RPar K NB) (h : Fin K) :
    blkStart θ (h.1 + 1) = blkStart θ h.1 + θ.1 h := by
  unfold blkStart
  have h1 : ∀ h' : Fin K,
      (if h'.1 < h.1 + 1 then θ.1 h' else 0) =
        (if h'.1 < h.1 then θ.1 h' else 0) + (if h' = h then θ.1 h' else 0) := by
    intro h'
    by_cases heq : h' = h
    · subst heq; simp
    · have hne : h'.1 ≠ h.1 := fun hc => heq (Fin.ext hc)
      by_cases hlt : h'.1 < h.1
      · have hlt' : h'.1 < h.1 + 1 := by omega
        simp [hlt, hlt', heq]
      · have hlt' : ¬ h'.1 < h.1 + 1 := by omega
        simp [hlt, hlt', heq]
  simp only [h1, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

lemma blockBats_contig {K NB : ℕ} (R : ℕ) (hR : 1 ≤ R) (θ : RPar K NB)
    (h : Fin K) (hℓ : 1 ≤ θ.1 h) :
    Contig (blkStart θ h.1) (blkStart θ h.1 + θ.1 h)
      ((List.range (nbIn R (θ.1 h))).map (fun b =>
        ⟨h.1, blkStart θ h.1 + b * R, min R (θ.1 h - b * R), depAt θ R h b,
          decide (b + 1 = nbIn R (θ.1 h))⟩)) := by
  set ℓ := θ.1 h
  set m := nbIn R ℓ
  have hm_ge : ℓ ≤ m * R := by
    have hdiv : R * m + (ℓ + R - 1) % R = ℓ + R - 1 := Nat.div_add_mod (ℓ + R - 1) R
    have hmod : (ℓ + R - 1) % R < R := Nat.mod_lt _ (by omega)
    have hcomm : R * m = m * R := mul_comm _ _
    omega
  have hstep : ∀ r ≤ m,
      Contig (blkStart θ h.1) (blkStart θ h.1 + min (r * R) ℓ)
        ((List.range r).map (fun b =>
          ⟨h.1, blkStart θ h.1 + b * R, min R (ℓ - b * R), depAt θ R h b,
            decide (b + 1 = m)⟩)) := by
    intro r
    induction r with
    | zero => intro _; simp [Contig]
    | succ r ih =>
      intro hr
      have hrlt : r * R < ℓ := by
        have h1 : r + 1 ≤ (ℓ + R - 1) / R := hr
        have h2 : (r + 1) * R ≤ ℓ + R - 1 := (Nat.le_div_iff_mul_le (by omega)).1 h1
        have : (r + 1) * R = r * R + R := by ring
        omega
      rw [List.range_succ, List.map_append]
      have hih := ih (by omega)
      rw [min_eq_left (Nat.le_of_lt hrlt)] at hih
      refine hih.append ?_
      simp only [List.map_cons, List.map_nil, Contig, true_and]
      have : (r + 1) * R = r * R + R := by ring
      omega
  have hfin := hstep m le_rfl
  rwa [min_eq_right hm_ge] at hfin

lemma batches_contig {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) :
    Contig 0 (totLen θ) (batches R θ) := by
  have hlen_pos : ∀ h : Fin K, 1 ≤ θ.1 h := by
    intro h
    have h1 : θ.1 ∈ Fintype.piFinset (fun _ : Fin K => lenSet c0 R) := (Finset.mem_product.1 hθ).1
    have h2 : θ.1 h ∈ lenSet c0 R := (Fintype.mem_piFinset.1 h1) h
    have h3 : ⌈5 * (R : ℝ) / c0⌉₊ ≤ θ.1 h := (Finset.mem_Icc.1 (Finset.mem_filter.1 h2).1).1
    have h4 : (0 : ℝ) < 5 * (R : ℝ) / c0 := by positivity
    have h5 : 0 < ⌈5 * (R : ℝ) / c0⌉₊ := Nat.ceil_pos.2 h4
    omega
  let f : Fin K → List Bat := fun h =>
    (List.range (nbIn R (θ.1 h))).map (fun b =>
      ⟨h.1, blkStart θ h.1 + b * R, min R (θ.1 h - b * R), depAt θ R h b,
        decide (b + 1 = nbIn R (θ.1 h))⟩)
  have hpref : ∀ n (hn : n ≤ K), Contig 0 (blkStart θ n) (((List.finRange K).take n).flatMap f) := by
    intro n
    induction n with
    | zero => intro _; simp [Contig, blkStart_zero]
    | succ n ih =>
      intro hn
      have hn' : n < K := by omega
      have htake : (List.finRange K).take (n + 1) =
          (List.finRange K).take n ++ [⟨n, hn'⟩] := by
        apply List.ext_getElem
        · simp [Nat.min_eq_left (by omega : n + 1 ≤ K), Nat.min_eq_left (by omega : n ≤ K)]
        · intro i h1 h2
          by_cases hin : i < n
          · rw [List.getElem_take, List.getElem_append_left (by simp; omega), List.getElem_take]
          · have hi : i = n := by simp at h1; omega
            rw [List.getElem_take, List.getElem_append_right (by simp; omega)]
            simp [hi, Nat.min_eq_left (by omega : n ≤ K)]
      rw [htake, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        blkStart_succ θ ⟨n, hn'⟩]
      exact (ih (by omega)).append (blockBats_contig R hR θ ⟨n, hn'⟩ (hlen_pos ⟨n, hn'⟩))
  have hK := hpref K le_rfl
  rwa [List.take_of_length_le (by simp)] at hK

lemma batAt_eq_getElem {K NB : ℕ} (R : ℕ) (θ : RPar K NB) {k : ℕ} (hk : k < nBat R θ) :
    batAt R θ k = (batches R θ)[k] := by
  unfold batAt; exact List.getD_eq_getElem _ _ hk

lemma batAt_bounds {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {k : ℕ} (hk : k < nBat R θ) :
    1 ≤ (batAt R θ k).len ∧ (batAt R θ k).len ≤ R ∧
      2 * R ≤ (batAt R θ k).dep ∧ (batAt R θ k).dep ≤ 3 * R := by
  have hmem : batAt R θ k ∈ batches R θ := by
    rw [batAt_eq_getElem R θ hk]; exact List.getElem_mem hk
  have hlen1 : 1 ≤ (batAt R θ k).len := by
    rw [batAt_eq_getElem R θ hk]; exact (batches_contig hc0 hR hθ).len_pos k hk
  unfold batches at hmem
  rw [List.mem_flatMap] at hmem
  obtain ⟨h, _, hbmem⟩ := hmem
  rw [List.mem_map] at hbmem
  obtain ⟨b, _, hBeq⟩ := hbmem
  rw [← hBeq] at hlen1 ⊢
  refine ⟨hlen1, Nat.min_le_left _ _, ?_⟩
  unfold depAt
  split_ifs with hb
  · have h2 := (Finset.mem_product.1 hθ).2
    have h3 := (Fintype.mem_piFinset.1 h2) h
    have h4 := (Fintype.mem_piFinset.1 h3) ⟨b, hb⟩
    exact Finset.mem_Icc.1 h4
  · dsimp only; omega

lemma totLen_le_mul_R {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) {θ : RPar K (nbMax c0)}
    (hθ : θ ∈ parSet c0 K R) :
    (totLen θ : ℝ) ≤ (10 * (K : ℝ) / c0) * (R : ℝ) := by
  unfold totLen blkStart
  have hsum : (∑ h' : Fin K, if (h' : ℕ) < K then θ.1 h' else 0) = ∑ h' : Fin K, θ.1 h' :=
    sum_congr rfl fun h' _ => if_pos h'.2
  rw [hsum, Nat.cast_sum]
  have hle : ∀ h' : Fin K, (θ.1 h' : ℝ) ≤ 10 * (R : ℝ) / c0 := fun h' => by
    have h1 := (Finset.mem_product.1 hθ).1
    have h2 := (Fintype.mem_piFinset.1 h1) h'
    have h3 : θ.1 h' ≤ ⌊10 * (R : ℝ) / c0⌋₊ := (Finset.mem_Icc.1 (Finset.mem_filter.1 h2).1).2
    exact (Nat.cast_le.2 h3).trans (Nat.floor_le (by positivity))
  calc ∑ h' : Fin K, (θ.1 h' : ℝ)
      ≤ ∑ _h' : Fin K, 10 * (R : ℝ) / c0 := sum_le_sum fun h' _ => hle h'
    _ = (K : ℝ) * (10 * (R : ℝ) / c0) := by simp
    _ = (10 * (K : ℝ) / c0) * (R : ℝ) := by ring

lemma batAt_start_add_len_le_totLen {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {k : ℕ} (hk : k < nBat R θ) :
    (batAt R θ k).start + (batAt R θ k).len ≤ totLen θ := by
  rw [batAt_eq_getElem R θ hk]
  exact (batches_contig hc0 hR hθ).end_le hk

lemma exists_bat_of_lt {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {k t : ℕ} (hk : k < nBat R θ)
    (ht : t < (batAt R θ k).start) :
    ∃ k' < k, (batAt R θ k').start ≤ t ∧ t < (batAt R θ k').start + (batAt R θ k').len := by
  have hc := batches_contig hc0 hR hθ
  induction k with
  | zero =>
    have h0 : (batAt R θ 0).start = 0 := by rw [batAt_eq_getElem R θ hk]; exact hc.head_start hk
    omega
  | succ k ih =>
    have hk' : k < nBat R θ := by omega
    have hstep : (batAt R θ k).start + (batAt R θ k).len = (batAt R θ (k + 1)).start := by
      rw [batAt_eq_getElem R θ hk', batAt_eq_getElem R θ hk]; exact hc.step k hk
    by_cases hle : (batAt R θ k).start ≤ t
    · exact ⟨k, Nat.lt_succ_self k, hle, by omega⟩
    · obtain ⟨j, hjk, hj1, hj2⟩ := ih hk' (by omega)
      exact ⟨j, by omega, hj1, hj2⟩

/-- `Rsc ≤ rx + 1` whenever `0 < c0 ≤ 1` (`SCBatchesDefs.lean:369`). -/
lemma Rsc_le_rx_add_one {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    {c0 : ℝ} (hc0 : 0 < c0) (hc01 : c0 ≤ 1) {W : V → ℝ} (hW : ∀ z, 0 ≤ W z) (x : V) :
    SCBatches.Rsc G d c0 W x ≤ SCCutsPre.rx G d W x + 1 := by
  have hVc : 0 < SCCutsPre.Vc G d W x :=
    SCCutsPre.Asm.Vc_pos_of hd (SCCutsPre.N.p4_charge_proof hd (SCCutsPre.N.p4_fail_proof hd))
      V G hdeg W hW x
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hVc1 : SCCutsPre.Vc G d W x ≤ 1 := min_le_left _ _
  have h1v : (1 : ℝ) ≤ 1 / SCCutsPre.Vc G d W x := (one_le_div hVc).2 hVc1
  have hlog0 : 0 ≤ Real.logb d (1 / SCCutsPre.Vc G d W x) := Real.logb_nonneg hd1 h1v
  set fl := ⌊c0 * Real.logb d (1 / SCCutsPre.Vc G d W x)⌋₊ with hfl
  have hfl_le : fl ≤ SCCutsPre.rx G d W x := by
    have h1 : c0 * Real.logb d (1 / SCCutsPre.Vc G d W x) ≤
        Real.logb d (1 / SCCutsPre.Vc G d W x) := by nlinarith
    have h2 : Real.logb d (1 / SCCutsPre.Vc G d W x) ≤ (SCCutsPre.rx G d W x : ℝ) :=
      Nat.le_ceil _
    exact Nat.floor_le_of_le (h1.trans h2)
  unfold SCBatches.Rsc SCTransport.scIdx
  change 2 ^ Nat.log 2 fl ≤ SCCutsPre.rx G d W x + 1
  by_cases h0 : fl = 0
  · rw [h0]; simp
  · exact (Nat.pow_log_le_self 2 h0).trans (hfl_le.trans (Nat.le_succ _))

/-! ### 3.4 Route prefixes, `fwdPaths`, `chkFwd`, and `fwdSet` -/

lemma rtPre_props {a₀ x : V} {M : ℕ} {u : List V} (hu : u ∈ rtPre G a₀ x M) :
    u.head? = some x ∧ u.Nodup ∧ u.IsChain G.Adj ∧ u.length = M + 1 ∧ a₀ ∉ u := by
  rw [rtPre, Finset.mem_filter, Walks.mem_pfrom] at hu
  exact ⟨hu.1.1, hu.1.2.1, hu.1.2.2, hu.2.1, hu.2.2⟩

lemma vtx_eq_getElem {x : V} {u : List V} {t : ℕ} (ht : t < u.length) :
    vtx x u t = u[t] := List.getD_eq_getElem u x ht

lemma prd_eq_getElem {a₀ : V} {u : List V} {t : ℕ} (ht0 : 1 ≤ t) (ht : t - 1 < u.length) :
    prd a₀ u t = u[t - 1] := by
  unfold prd; rw [if_neg (by omega)]; exact List.getD_eq_getElem u a₀ ht

lemma vtx_zero_eq {x : V} {u : List V} (hh : u.head? = some x) : vtx x u 0 = x := by
  cases u with
  | nil => simp at hh
  | cons v vs => simp only [List.head?_cons, Option.some.injEq] at hh; simp [vtx, hh]

lemma rtPre_adj_prd_vtx {a₀ x : V} (hadj : G.Adj a₀ x) {M : ℕ} {u : List V}
    (hu : u ∈ rtPre G a₀ x M) {t : ℕ} (ht : t ≤ M) :
    G.Adj (prd a₀ u t) (vtx x u t) := by
  obtain ⟨hh, _, hch, hlen, _⟩ := rtPre_props G hu
  cases t with
  | zero => rw [vtx_zero_eq hh]; simpa [prd] using hadj
  | succ t' =>
    rw [prd_eq_getElem (by omega) (by omega), vtx_eq_getElem (by omega)]
    exact List.isChain_iff_getElem.1 hch t' (by omega)

/-- Subpath `[prd t₀, vtx t₀, …, vtx (t₀ + j)]` extracted from `u`. -/
def routeSeg (a₀ : V) (u : List V) (t₀ j : ℕ) : List V :=
  if t₀ = 0 then a₀ :: u.take (j + 1) else (u.drop (t₀ - 1)).take (j + 2)

lemma routeSeg_length {a₀ : V} {u : List V} {M t₀ j : ℕ} (hlen : u.length = M + 1)
    (h : t₀ + j ≤ M) : (routeSeg a₀ u t₀ j).length = j + 2 := by
  unfold routeSeg
  split_ifs with ht0
  · simp [Nat.min_eq_left (by omega : j + 1 ≤ u.length)]
  · simp [Nat.min_eq_left (by omega : j + 2 ≤ u.length - (t₀ - 1))]

lemma getLastD_eq_getElem_of_len {α : Type*} {q : List α} {n : ℕ} (dflt : α)
    (h : q.length = n + 1) : q.getLastD dflt = q[n]'(by omega) := by
  rw [List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
  have hidx : q.length - 1 = n := by omega
  simp [hidx, List.getElem?_eq_getElem (by omega : n < q.length)]

lemma routeSeg_getElem {a₀ x : V} {u : List V} {M t₀ j : ℕ} (hlen : u.length = M + 1)
    (h : t₀ + j ≤ M) {i : ℕ} (hi : i < (routeSeg a₀ u t₀ j).length) :
    (routeSeg a₀ u t₀ j)[i] = if i = 0 then prd a₀ u t₀ else vtx x u (t₀ + i - 1) := by
  have hi' : i < j + 2 := by rwa [routeSeg_length hlen h] at hi
  by_cases ht0 : t₀ = 0
  · subst ht0
    by_cases hi0 : i = 0
    · subst hi0; simp [routeSeg, prd]
    · cases i with
      | zero => contradiction
      | succ i' =>
        simp only [routeSeg, ↓reduceIte, List.getElem_cons_succ, List.getElem_take,
          Nat.succ_ne_zero]
        rw [vtx_eq_getElem (by omega)]; simp
  · by_cases hi0 : i = 0
    · subst hi0
      simp only [routeSeg, if_neg ht0, List.getElem_take, List.getElem_drop, add_zero, ↓reduceIte]
      rw [prd_eq_getElem (by omega) (by omega)]
    · simp only [routeSeg, if_neg ht0, if_neg hi0, List.getElem_take, List.getElem_drop]
      rw [vtx_eq_getElem (by omega)]; congr 1; omega

lemma routeSeg_mem_fwdPaths {a₀ x : V} (hadj : G.Adj a₀ x) {M : ℕ} {u : List V}
    (hu : u ∈ rtPre G a₀ x M) {t₀ j : ℕ} (h : t₀ + j ≤ M) :
    routeSeg a₀ u t₀ j ∈ SCLarge.fwdPaths G (prd a₀ u t₀) (vtx x u t₀) j := by
  obtain ⟨hh, hnd, hch, hlen, ha0⟩ := rtPre_props G hu
  have hqlen : (routeSeg a₀ u t₀ j).length = j + 2 := routeSeg_length hlen h
  unfold SCLarge.fwdPaths
  rw [Finset.mem_filter, Walks.mem_pfrom]
  refine ⟨⟨?_, ?_, ?_⟩, hqlen, ?_⟩
  · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < (routeSeg a₀ u t₀ j).length)]
    congr 1; simpa using routeSeg_getElem (a₀ := a₀) (x := x) hlen h (i := 0) (by omega)
  · unfold routeSeg
    split_ifs with ht0
    · rw [List.nodup_cons]
      exact ⟨fun hm => ha0 (List.mem_of_mem_take hm), hnd.take⟩
    · exact hnd.drop.take
  · rw [List.isChain_iff_getElem]
    intro i hi
    have h1 := routeSeg_getElem (a₀ := a₀) (x := x) hlen h (i := i) (by omega)
    have h2 := routeSeg_getElem (a₀ := a₀) (x := x) hlen h (i := i + 1) hi
    rw [h1, h2]; simp only [Nat.succ_ne_zero, ↓reduceIte]
    by_cases hi0 : i = 0
    · subst hi0; simpa using rtPre_adj_prd_vtx G hadj hu (t := t₀) (by omega)
    · rw [if_neg hi0]
      have hsub : t₀ + (i + 1) - 1 = t₀ + i := by omega
      rw [hsub, vtx_eq_getElem (by omega), vtx_eq_getElem (by omega)]
      have hidx : t₀ + i - 1 + 1 = t₀ + i := by omega
      simpa [hidx] using List.isChain_iff_getElem.1 hch (t₀ + i - 1) (by omega)
  · rw [List.getElem?_eq_getElem (by omega : 1 < (routeSeg a₀ u t₀ j).length)]
    congr 1; simpa using routeSeg_getElem (a₀ := a₀) (x := x) hlen h (i := 1) (by omega)

lemma routeSeg_getLastD {a₀ x : V} {u : List V} {M t₀ j : ℕ} (hlen : u.length = M + 1)
    (h : t₀ + j ≤ M) (dflt : V) :
    (routeSeg a₀ u t₀ j).getLastD dflt = vtx x u (t₀ + j) := by
  have hqlen := routeSeg_length (a₀ := a₀) hlen h
  rw [getLastD_eq_getElem_of_len dflt hqlen]
  simpa using routeSeg_getElem (x := x) hlen h (i := j + 1) (by omega)

lemma routeSeg_prev {a₀ x : V} {u : List V} {M t₀ j : ℕ} (hlen : u.length = M + 1)
    (h : t₀ + j ≤ M) (dflt : V) :
    (routeSeg a₀ u t₀ j).getD j dflt = prd a₀ u (t₀ + j) := by
  have hqlen := routeSeg_length (a₀ := a₀) hlen h
  rw [List.getD_eq_getElem _ _ (by omega : j < (routeSeg a₀ u t₀ j).length)]
  rw [routeSeg_getElem (x := x) hlen h (i := j) (by omega)]
  split_ifs with hj0
  · subst hj0; simp
  · rw [vtx_eq_getElem (by omega), prd_eq_getElem (by omega) (by omega)]

lemma fwdPaths_props {p₀ v₀ : V} {r : ℕ} {q : List V} (hq : q ∈ SCLarge.fwdPaths G p₀ v₀ r) :
    q.head? = some p₀ ∧ q.Nodup ∧ q.IsChain G.Adj ∧ q.length = r + 2 ∧ q[1]? = some v₀ ∧
    G.Adj (q.getD r p₀) (q.getLastD p₀) := by
  unfold SCLarge.fwdPaths at hq
  rw [Finset.mem_filter, Walks.mem_pfrom] at hq
  obtain ⟨⟨hh, hnd, hch⟩, hlen, h1⟩ := hq
  refine ⟨hh, hnd, hch, hlen, h1, ?_⟩
  rw [List.getD_eq_getElem _ _ (by omega : r < q.length), getLastD_eq_getElem_of_len p₀ hlen]
  exact List.isChain_iff_getElem.1 hch r (by omega)

lemma fwdPaths_zero_mem {p₀ v₀ : V} (hadj : G.Adj p₀ v₀) :
    [p₀, v₀] ∈ SCLarge.fwdPaths G p₀ v₀ 0 := by
  unfold SCLarge.fwdPaths
  rw [Finset.mem_filter, Walks.mem_pfrom]
  refine ⟨⟨rfl, ?_, List.isChain_pair.2 hadj⟩, rfl, rfl⟩
  simp [G.ne_of_adj hadj]

lemma fwdPaths_zero_eq {p₀ v₀ : V} {q : List V} (hq : q ∈ SCLarge.fwdPaths G p₀ v₀ 0) :
    q = [p₀, v₀] := by
  obtain ⟨hh, _, _, hlen, h1, _⟩ := fwdPaths_props G hq
  rcases q with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩ <;> simp at hh hlen h1
  rw [hh, h1]

lemma fwdPath_take {p₀ v₀ : V} {r j : ℕ} {q : List V} (hq : q ∈ SCLarge.fwdPaths G p₀ v₀ r)
    (hj : j ≤ r) : q.take (j + 2) ∈ SCLarge.fwdPaths G p₀ v₀ j := by
  obtain ⟨hh, hnd, hch, hlen, h1, _⟩ := fwdPaths_props G hq
  unfold SCLarge.fwdPaths
  rw [Finset.mem_filter, Walks.mem_pfrom]
  have htlen : (q.take (j + 2)).length = j + 2 := by simp [Nat.min_eq_left (by omega : j + 2 ≤ q.length)]
  refine ⟨⟨?_, hnd.take, (List.isChain_append.1 (by rwa [List.take_append_drop (j + 2) q])).1⟩,
    htlen, ?_⟩
  · cases q with
    | nil => simp at hlen
    | cons a t => simpa using hh
  · rw [List.getElem?_eq_getElem (by omega : 1 < (q.take (j + 2)).length), List.getElem_take]
    rwa [List.getElem?_eq_getElem (by omega : 1 < q.length)] at h1

lemma fwdPath_dropLast {p₀ v₀ : V} {r : ℕ} {q : List V} (hq : q ∈ SCLarge.fwdPaths G p₀ v₀ (r + 1)) :
    q.dropLast ∈ SCLarge.fwdPaths G p₀ v₀ r ∧ q.dropLast.getLastD p₀ = q.getD (r + 1) p₀ := by
  obtain ⟨_, _, _, hlen, _, _⟩ := fwdPaths_props G hq
  have hdl : q.dropLast = q.take (r + 2) := by rw [List.dropLast_eq_take, hlen]; simp
  refine ⟨hdl ▸ fwdPath_take G hq (Nat.le_succ r), ?_⟩
  have h1 : (q.take (r + 2)).length = r + 2 := by simp [Nat.min_eq_left (by omega : r + 2 ≤ q.length)]
  rw [hdl, getLastD_eq_getElem_of_len p₀ h1, List.getElem_take,
    List.getD_eq_getElem q p₀ (by omega)]

lemma fwdPath_extend {d D r : ℕ} {O Inc : Finset V} {p₀ v₀ z : V}
    (hchk : chkFwd G d O Inc p₀ v₀ D) (hp0 : p₀ ∈ Inc)
    {q : List V} (hq : q ∈ SCLarge.fwdPaths G p₀ v₀ r) (hr : r < D)
    (hz : z ∈ kidsF G (q.getD r p₀) (q.getLastD p₀)) :
    q ++ [z] ∈ SCLarge.fwdPaths G p₀ v₀ (r + 1) := by
  obtain ⟨hh, hnd, hch, hlen, h1, _⟩ := fwdPaths_props G hq
  set y := q.getLastD p₀ with hydef
  have hy_eq : q[r + 1]'(by omega) = y := (getLastD_eq_getElem_of_len p₀ hlen).symm
  have hprev_eq : q.getD r p₀ = q[r]'(by omega) := List.getD_eq_getElem q p₀ (by omega)
  unfold kidsF at hz
  rw [Finset.mem_erase, SimpleGraph.mem_neighborFinset, hprev_eq] at hz
  obtain ⟨hzne, hadj_yz⟩ := hz
  have hz_not_mem : z ∉ q := by
    intro hzm
    obtain ⟨i, hi, hqi⟩ := List.mem_iff_getElem.1 hzm
    by_cases hi_last : i = r + 1
    · subst hi_last; rw [hy_eq] at hqi; exact G.ne_of_adj hadj_yz hqi
    · by_cases hi_prev : i = r
      · subst hi_prev; exact hzne hqi.symm
      · by_cases hi0 : i = 0
        · subst hi0
          have hq0 : q[0]'(by omega) = p₀ := by
            rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < q.length)] at hh
            exact Option.some.inj hh
          have hz_p0 : z = p₀ := hqi.symm.trans hq0
          rcases hz_p0.symm with rfl
          have hr1 : 1 ≤ r := by omega
          have hno := (hchk.2.2 r hr1 (by omega) q hq).2.2 p₀ hp0
          exact hno hadj_yz
        · -- `1 ≤ i < r`: `q.take (i + 1) ++ [y]` is in `fwdPaths G p₀ v₀ i` and ends at `y`, contradicting injectivity.
          have hi1 : 1 ≤ i := by omega
          have hilt : i < r := by omega
          set q' := q.take (i + 1) ++ [y] with hq'def
          have hq'_len : q'.length = i + 2 := by
            simp [hq'def, Nat.min_eq_left (by omega : i + 1 ≤ q.length)]
          have hy_not_take : y ∉ q.take (i + 1) := by
            intro hm
            obtain ⟨j, hj, hqj⟩ := List.mem_iff_getElem.1 hm
            rw [List.length_take] at hj
            have hjl : j < q.length := by omega
            rw [List.getElem_take] at hqj
            have hinj := (List.nodup_iff_injective_getElem.1 hnd)
              (a₁ := ⟨j, hjl⟩) (a₂ := ⟨r + 1, by omega⟩) (hqj.trans hy_eq.symm)
            have : j = r + 1 := congrArg Fin.val hinj
            omega
          have hq'_mem : q' ∈ SCLarge.fwdPaths G p₀ v₀ i := by
            unfold SCLarge.fwdPaths
            rw [Finset.mem_filter, Walks.mem_pfrom]
            refine ⟨⟨?_, ?_, ?_⟩, hq'_len, ?_⟩
            · cases q with
              | nil => simp at hlen
              | cons a t => simpa [hq'def] using hh
            · rw [hq'def, List.nodup_append]
              exact ⟨hnd.take, List.nodup_singleton y, fun a ha b hb => by
                simp only [List.mem_singleton] at hb; subst hb; intro h; exact hy_not_take (h ▸ ha)⟩
            · rw [hq'def, List.isChain_append]
              refine ⟨(List.isChain_append.1 (by rwa [List.take_append_drop (i + 1) q])).1,
                List.isChain_singleton y, fun a ha b hb => ?_⟩
              simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb; subst hb
              have htl : (q.take (i + 1)).length = i + 1 := by
                simp [Nat.min_eq_left (by omega : i + 1 ≤ q.length)]
              have ha' : a = q[i] := by
                rw [Option.mem_def, List.getLast?_eq_getElem?, htl] at ha
                simp only [Nat.add_sub_cancel] at ha
                rw [List.getElem?_eq_getElem (by omega : i < (q.take (i + 1)).length)] at ha
                simpa using (Option.some.inj ha).symm
              rw [ha', hqi]; exact hadj_yz.symm
            · have h1lt : 1 < (q.take (i + 1)).length := by
                simp [Nat.min_eq_left (by omega : i + 1 ≤ q.length)]; omega
              rw [hq'def, List.getElem?_append_left h1lt, List.getElem?_eq_getElem h1lt,
                List.getElem_take]
              rwa [List.getElem?_eq_getElem (by omega : 1 < q.length)] at h1
          have hq'_last : q'.getLastD p₀ = y := by simp [hq'def]
          have heq := hchk.2.1 i (by omega) r (by omega) q' hq'_mem q hq hq'_last
          have hlen_eq := congrArg List.length heq
          omega
  unfold SCLarge.fwdPaths
  rw [Finset.mem_filter, Walks.mem_pfrom]
  refine ⟨⟨?_, ?_, ?_⟩, by simp [hlen], ?_⟩
  · cases q with
    | nil => simp at hlen
    | cons a t => simpa using hh
  · rw [List.nodup_append]
    exact ⟨hnd, List.nodup_singleton z, fun a ha b hb => by
      simp only [List.mem_singleton] at hb; subst hb; intro h; exact hz_not_mem (h ▸ ha)⟩
  · rw [List.isChain_append]
    refine ⟨hch, List.isChain_singleton z, fun a ha b hb => ?_⟩
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hb; subst hb
    have hqne : q ≠ [] := by intro h; rw [h] at hlen; simp at hlen
    have ha' : a = y := ((Walks.getLastD_eq_iff hqne).2 (Option.mem_def.1 ha)).symm
    rw [ha']; exact hadj_yz
  · rw [List.getElem?_append_left (by omega : 1 < q.length)]; exact h1

lemma fwdPath_no_extra_edge {d D r r' : ℕ} {O Inc : Finset V} {p₀ v₀ : V}
    (hchk : chkFwd G d O Inc p₀ v₀ D) (hp0 : p₀ ∈ Inc)
    {q : List V} (hq : q ∈ SCLarge.fwdPaths G p₀ v₀ r) (hr : r < D)
    {q' : List V} (hq' : q' ∈ SCLarge.fwdPaths G p₀ v₀ r') (hr' : r' ≤ D)
    (hadj : G.Adj (q.getLastD p₀) (q'.getLastD p₀)) :
    (1 ≤ r ∧ q' = q.dropLast) ∨ q' = q ++ [q'.getLastD p₀] := by
  by_cases hprev : q'.getLastD p₀ = q.getD r p₀
  · left
    cases r with
    | zero =>
      exfalso
      have hq0 := fwdPaths_zero_eq G hq
      subst hq0
      simp only [List.getD_cons_zero] at hprev
      obtain ⟨hh', hnd', _, hlen', _, _⟩ := fwdPaths_props G hq'
      have h0 : q'[0]'(by omega) = p₀ := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < q'.length)] at hh'
        exact Option.some.inj hh'
      have hl : q'[r' + 1]'(by omega) = p₀ := by
        rw [← getLastD_eq_getElem_of_len p₀ hlen']; exact hprev
      have hinj := (List.nodup_iff_injective_getElem.1 hnd')
        (a₁ := ⟨r' + 1, by omega⟩) (a₂ := ⟨0, by omega⟩) (hl.trans h0.symm)
      simp at hinj
    | succ r1 =>
      refine ⟨Nat.succ_pos r1, ?_⟩
      obtain ⟨hdl, hdl_last⟩ := fwdPath_dropLast G hq
      exact hchk.2.1 r' hr' r1 (by omega) q' hq' q.dropLast hdl (hprev.trans hdl_last.symm)
  · right
    have hz : q'.getLastD p₀ ∈ kidsF G (q.getD r p₀) (q.getLastD p₀) := by
      unfold kidsF; rw [mem_erase, SimpleGraph.mem_neighborFinset]; exact ⟨hprev, hadj⟩
    have hext := fwdPath_extend G hchk hp0 hq hr hz
    exact hchk.2.1 r' hr' (r + 1) (by omega) q' hq' (q ++ [q'.getLastD p₀]) hext (by simp)

lemma fwdPaths_concat {d D i j : ℕ} {O Inc : Finset V} {p₀ v₀ : V}
    (hchk : chkFwd G d O Inc p₀ v₀ D) (hp0 : p₀ ∈ Inc)
    {q₀ : List V} (hq₀ : q₀ ∈ SCLarge.fwdPaths G p₀ v₀ i) (hij : i + j ≤ D) :
    ∀ {q₁ : List V}, q₁ ∈ SCLarge.fwdPaths G (q₀.getD i p₀) (q₀.getLastD p₀) j →
      q₀.dropLast ++ q₁.tail ∈ SCLarge.fwdPaths G p₀ v₀ (i + j) ∧
      (q₀.dropLast ++ q₁.tail).getLastD p₀ = q₁.getLastD (q₀.getD i p₀) ∧
      (q₀.dropLast ++ q₁.tail).getD (i + j) p₀ = q₁.getD j (q₀.getD i p₀) := by
  induction j with
  | zero =>
    intro q₁ hq₁
    have h1 := fwdPaths_zero_eq G hq₁
    subst h1
    obtain ⟨_, _, _, hlen₀, _, _⟩ := fwdPaths_props G hq₀
    have hq₀ne : q₀ ≠ [] := by intro h; rw [h] at hlen₀; simp at hlen₀
    have hcat : q₀.dropLast ++ [q₀.getLastD p₀] = q₀ := by
      have : q₀.getLastD p₀ = q₀.getLast hq₀ne := by
        rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hq₀ne]; rfl
      rw [this, List.dropLast_append_getLast hq₀ne]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.tail_cons, Nat.add_zero, hcat]; exact hq₀
    · rw [List.tail_cons, hcat]; simp [List.getLastD_eq_getLast?]
    · rw [List.tail_cons, Nat.add_zero, hcat]; rfl
  | succ j ih =>
    intro q₁ hq₁
    obtain ⟨_, _, _, hlen₁, _, hadj₁⟩ := fwdPaths_props G hq₁
    obtain ⟨hdl₁, hdl₁_last⟩ := fwdPath_dropLast G hq₁
    obtain ⟨hQ, hQlast, hQprev⟩ := ih (by omega) hdl₁
    set z := q₁.getLastD (q₀.getD i p₀) with hzdef
    have hz_ne : z ≠ q₁.dropLast.getD j (q₀.getD i p₀) := by
      obtain ⟨_, hnd₁, _, _, _, _⟩ := fwdPaths_props G hq₁
      have h1 : z = q₁[j + 2]'(by omega) := getLastD_eq_getElem_of_len _ hlen₁
      have h2 : q₁.dropLast.getD j (q₀.getD i p₀) = q₁[j]'(by omega) := by
        have hlen_dl : q₁.dropLast.length = j + 2 := by simp [hlen₁]
        rw [List.getD_eq_getElem _ _ (by omega : j < q₁.dropLast.length),
          List.getElem_dropLast (by omega)]
      rw [h1, h2]
      intro heq
      have hinj := (List.nodup_iff_injective_getElem.1 hnd₁)
        (a₁ := ⟨j + 2, by omega⟩) (a₂ := ⟨j, by omega⟩) heq
      simp at hinj
    have hzkids : z ∈ kidsF G ((q₀.dropLast ++ q₁.dropLast.tail).getD (i + j) p₀)
        ((q₀.dropLast ++ q₁.dropLast.tail).getLastD p₀) := by
      unfold kidsF
      rw [hQprev, hQlast, hdl₁_last, mem_erase, SimpleGraph.mem_neighborFinset]
      exact ⟨hz_ne, hadj₁⟩
    have hext := fwdPath_extend G hchk hp0 hQ (by omega) hzkids
    have hq₁_ne : q₁ ≠ [] := by intro h; rw [h] at hlen₁; simp at hlen₁
    have hq₁_tail_eq : q₁.dropLast.tail ++ [z] = q₁.tail := by
      have hsplit : q₁.dropLast ++ [z] = q₁ := by
        have : z = q₁.getLast hq₁_ne := by
          rw [hzdef, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hq₁_ne]; rfl
        rw [this, List.dropLast_append_getLast hq₁_ne]
      cases q₁ with
      | nil => simp at hlen₁
      | cons a t =>
        cases t with
        | nil => simp at hlen₁
        | cons b t' =>
          have hdl_cons : (a :: b :: t').dropLast = a :: (b :: t').dropLast := rfl
          rw [hdl_cons] at hsplit ⊢
          simpa using congrArg List.tail hsplit
    have hcat_eq : (q₀.dropLast ++ q₁.dropLast.tail) ++ [z] = q₀.dropLast ++ q₁.tail := by
      rw [List.append_assoc, hq₁_tail_eq]
    rw [hcat_eq] at hext
    refine ⟨hext, ?_, ?_⟩
    · rw [← hcat_eq]; simp
    · rw [← hcat_eq]
      have hlen_pre : (q₀.dropLast ++ q₁.dropLast.tail).length = i + j + 2 :=
        (fwdPaths_props G hQ).2.2.2.1
      have hlen_full : ((q₀.dropLast ++ q₁.dropLast.tail) ++ [z]).length = i + j + 3 := by
        rw [List.length_append, hlen_pre]; rfl
      rw [List.getD_eq_getElem _ _ (by omega : i + (j + 1) < ((q₀.dropLast ++ q₁.dropLast.tail) ++ [z]).length),
        List.getElem_append_left (by omega : i + (j + 1) < (q₀.dropLast ++ q₁.dropLast.tail).length),
        ← getLastD_eq_getElem_of_len (n := i + (j + 1)) p₀ (by omega), hQlast, hdl₁_last]

lemma fwdPaths_split {p₀ v₀ : V} {i j : ℕ} {q : List V}
    (hq : q ∈ SCLarge.fwdPaths G p₀ v₀ (i + j)) :
    let q₀ := q.take (i + 2)
    q.drop i ∈ SCLarge.fwdPaths G (q₀.getD i p₀) (q₀.getLastD p₀) j ∧
    (q.drop i).getLastD (q₀.getD i p₀) = q.getLastD p₀ := by
  obtain ⟨_, hnd, hch, hlen, _, _⟩ := fwdPaths_props G hq
  dsimp only
  set q₀ := q.take (i + 2) with hq0def
  have hlen0 : q₀.length = i + 2 := by simp [hq0def, Nat.min_eq_left (by omega : i + 2 ≤ q.length)]
  have hprev : q₀.getD i p₀ = q[i]'(by omega) := by
    rw [List.getD_eq_getElem _ _ (by omega : i < q₀.length)]
    simp only [hq0def, List.getElem_take]
  have hlast0 : q₀.getLastD p₀ = q[i + 1]'(by omega) := by
    rw [getLastD_eq_getElem_of_len p₀ hlen0]
    simp only [hq0def, List.getElem_take]
  have hdlen : (q.drop i).length = j + 2 := by simp [hlen]; omega
  refine ⟨?_, ?_⟩
  · unfold SCLarge.fwdPaths
    rw [Finset.mem_filter, Walks.mem_pfrom]
    refine ⟨⟨?_, hnd.drop, (List.isChain_append.1 (by rwa [List.take_append_drop i q])).2.1⟩,
      hdlen, ?_⟩
    · rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < (q.drop i).length),
        List.getElem_drop]
      simp only [add_zero, hprev]
    · rw [List.getElem?_eq_getElem (by omega : 1 < (q.drop i).length),
        List.getElem_drop, hlast0]
  · rw [getLastD_eq_getElem_of_len _ hdlen, List.getElem_drop,
      getLastD_eq_getElem_of_len p₀ hlen]
    congr 1

lemma fwdSet_subtree_iff {d D i T : ℕ} {O Inc : Finset V} {p₀ v₀ y : V}
    (hchk : chkFwd G d O Inc p₀ v₀ D) (hp0 : p₀ ∈ Inc)
    {q₀ : List V} (hq₀ : q₀ ∈ SCLarge.fwdPaths G p₀ v₀ i) (hiT : i < T) (hTD : T ≤ D) :
    y ∈ fwdSet G (q₀.getD i p₀) (q₀.getLastD p₀) (T - i) ↔
      ∃ j < T, ∃ q ∈ SCLarge.fwdPaths G p₀ v₀ j, q₀ <+: q ∧ q.getLastD p₀ = y := by
  constructor
  · intro hy
    unfold fwdSet at hy
    rw [mem_biUnion] at hy
    obtain ⟨m, hm, hym⟩ := hy
    rw [mem_range] at hm
    rw [mem_image] at hym
    obtain ⟨q₁, hq₁, rfl⟩ := hym
    obtain ⟨hcat, hlast, _⟩ := fwdPaths_concat G hchk hp0 hq₀ (by omega) hq₁
    refine ⟨i + m, by omega, q₀.dropLast ++ q₁.tail, hcat, ?_, hlast⟩
    obtain ⟨_, _, _, hlen₀, _, _⟩ := fwdPaths_props G hq₀
    obtain ⟨_, _, _, hlen₁, h1₁, _⟩ := fwdPaths_props G hq₁
    have hq₀ne : q₀ ≠ [] := by intro h; rw [h] at hlen₀; simp at hlen₀
    have hq₁_tail_hd : q₁.tail.head? = some (q₀.getLastD p₀) := by
      cases q₁ with
      | nil => simp at hlen₁
      | cons a t =>
        cases t with
        | nil => simp at hlen₁
        | cons b t' => simpa using h1₁
    cases hqt : q₁.tail with
    | nil => rw [hqt] at hq₁_tail_hd; simp at hq₁_tail_hd
    | cons b t' =>
      rw [hqt] at hq₁_tail_hd
      have hb : b = q₀.getLastD p₀ := Option.some.inj hq₁_tail_hd
      subst hb
      have hq₀_eq : q₀.dropLast ++ [q₀.getLastD p₀] = q₀ := by
        have : q₀.getLastD p₀ = q₀.getLast hq₀ne := by
          rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hq₀ne]; rfl
        rw [this, List.dropLast_append_getLast hq₀ne]
      exact ⟨t', by rw [← hq₀_eq]; simp⟩
  · rintro ⟨j, hjT, q, hq, hpref, rfl⟩
    have hij : i ≤ j := by
      have h1 := hpref.length_le
      have h2 := (fwdPaths_props G hq₀).2.2.2.1
      have h3 := (fwdPaths_props G hq).2.2.2.1
      omega
    have hq₀_eq : q.take (i + 2) = q₀ := by
      obtain ⟨r, rfl⟩ := hpref
      have hlen₀ := (fwdPaths_props G hq₀).2.2.2.1
      rw [List.take_left' hlen₀]
    have hsplit := fwdPaths_split G (i := i) (j := j - i) (by rwa [Nat.add_sub_of_le hij])
    rw [hq₀_eq] at hsplit
    unfold fwdSet
    rw [mem_biUnion]
    refine ⟨j - i, mem_range.2 (by omega), mem_image.2 ⟨q.drop i, hsplit.1, hsplit.2⟩⟩

/-- Every `fwdSet` inside a `chkFwd` ball is a `TreeReg`, and its `ipath`s are `q.tail`. -/
lemma fwdSet_tree_reg {d D T : ℕ} {lamLo : ℝ} {lam : V → ℝ} {O Inc : Finset V} {p₀ v₀ : V}
    (hchk : chkFwd G d O Inc p₀ v₀ D) (hp0 : p₀ ∈ Inc) (hadj : G.Adj p₀ v₀)
    (hT1 : 1 ≤ T) (hTD : T ≤ D) (hlam : SCCutsPre.LamOK d lamLo lam) :
    TreeReg G d lamLo lam (fwdSet G p₀ v₀ T) v₀ ∧
    ∀ γ ∈ ipath G (fwdSet G p₀ v₀ T) v₀,
      γ.length - 1 < T ∧ p₀ :: γ ∈ SCLarge.fwdPaths G p₀ v₀ (γ.length - 1) := by
  have hv₀_mem : v₀ ∈ fwdSet G p₀ v₀ T := by
    unfold fwdSet; rw [mem_biUnion]
    exact ⟨0, mem_range.2 (by omega), mem_image.2 ⟨[p₀, v₀], fwdPaths_zero_mem G hadj, rfl⟩⟩
  have hipath_char : ∀ γ ∈ ipath G (fwdSet G p₀ v₀ T) v₀,
      γ.length - 1 < T ∧ p₀ :: γ ∈ SCLarge.fwdPaths G p₀ v₀ (γ.length - 1) := by
    intro γ
    suffices ∀ n : ℕ, ∀ γ ∈ ipath G (fwdSet G p₀ v₀ T) v₀, γ.length = n + 1 →
        n < T ∧ p₀ :: γ ∈ SCLarge.fwdPaths G p₀ v₀ n by
      intro hγ
      have hne := ne_nil_of_mem_ipath G hγ
      have hpos : 1 ≤ γ.length := List.length_pos_iff.2 hne
      exact this (γ.length - 1) γ hγ (by omega)
    intro n
    induction n with
    | zero =>
      intro γ hγ hlen
      obtain ⟨⟨hhd, _, _⟩, _⟩ := (mem_ipath G).1 hγ
      rcases γ with _ | ⟨a, _ | ⟨b, t⟩⟩ <;> simp at hhd hlen
      subst hhd
      exact ⟨by omega, fwdPaths_zero_mem G hadj⟩
    | succ m ih =>
      intro γ hγ hlen
      have hne : γ ≠ [] := by intro h; rw [h] at hlen; simp at hlen
      have hdl_ne : γ.dropLast ≠ [] := by
        intro h; have := congrArg List.length h; simp at this; omega
      have hdl_mem : γ.dropLast ∈ ipath G (fwdSet G p₀ v₀ T) v₀ :=
        prefix_mem_ipath G hγ (List.dropLast_prefix γ) hdl_ne
      obtain ⟨hmT, hq⟩ := ih γ.dropLast hdl_mem (by simp [hlen])
      set y := γ.getLastD v₀ with hydef
      have hy_mem : y ∈ fwdSet G p₀ v₀ T := getLastD_mem_I G hγ
      unfold fwdSet at hy_mem
      rw [mem_biUnion] at hy_mem
      obtain ⟨r', hr'T, hyr'⟩ := hy_mem
      rw [mem_range] at hr'T
      rw [mem_image] at hyr'
      obtain ⟨q', hq', hq'last⟩ := hyr'
      have hch := ((mem_ipath G).1 hγ).1.2.2
      have hsplit : γ.dropLast ++ [y] = γ := by
        have : y = γ.getLast hne := by
          rw [hydef, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]; rfl
        rw [this, List.dropLast_append_getLast hne]
      rw [← hsplit, List.isChain_append] at hch
      have hadj_y : G.Adj ((p₀ :: γ.dropLast).getLastD p₀) (q'.getLastD p₀) := by
        rw [hq'last]
        have h1 : (p₀ :: γ.dropLast).getLastD p₀ = γ.dropLast.getLastD v₀ := by
          rw [List.getLastD_eq_getLast?, List.getLast?_cons_of_ne_nil hdl_ne,
            List.getLastD_eq_getLast?]
          cases h : γ.dropLast.getLast? with
          | none => exact absurd (List.getLast?_eq_none_iff.1 h) hdl_ne
          | some w => rfl
        rw [h1]
        exact hch.2.2 (γ.dropLast.getLastD v₀) ((Walks.getLastD_eq_iff hdl_ne).1 rfl) y rfl
      rcases fwdPath_no_extra_edge G hchk hp0 hq (by omega) hq' (by omega) hadj_y with
        ⟨hm1, hq'eq⟩ | hq'eq
      · exfalso
        have hnd := ((mem_ipath G).1 hγ).1.2.1
        rw [← hsplit, List.nodup_append] at hnd
        have hy_in_dl : y ∈ γ.dropLast := by
          rw [← hq'last, hq'eq]
          have hdl_q : (p₀ :: γ.dropLast).dropLast = p₀ :: γ.dropLast.dropLast := by
            cases h : γ.dropLast with
            | nil => exact absurd h hdl_ne
            | cons a t => rfl
          rw [hdl_q]
          have hdl2_ne : γ.dropLast.dropLast ≠ [] := by
            intro h; have := congrArg List.length h; simp [hlen] at this; omega
          have hgl_eq : (p₀ :: γ.dropLast.dropLast).getLastD p₀ = γ.dropLast.dropLast.getLastD p₀ := by
            rw [List.getLastD_eq_getLast?, List.getLast?_cons_of_ne_nil hdl2_ne,
              ← List.getLastD_eq_getLast?]
          rw [hgl_eq]
          exact List.dropLast_subset _ (getLastD_mem hdl2_ne p₀)
        exact hnd.2.2 y hy_in_dl y (List.mem_singleton_self y) rfl
      · rw [hq'last] at hq'eq
        have heq_len := congrArg List.length hq'eq
        have hl1 := (fwdPaths_props G hq').2.2.2.1
        have hr'_eq : r' = m + 1 := by simp [hl1] at heq_len; omega
        subst hr'_eq
        have hcat : p₀ :: γ = (p₀ :: γ.dropLast) ++ [y] := by
          conv_lhs => rw [← hsplit]
          rfl
        exact ⟨hr'T, by rw [hcat, ← hq'eq]; exact hq'⟩
  refine ⟨⟨hv₀_mem, fun y hy => ?_, fun γ₁ hγ₁ γ₂ hγ₂ hlast => ?_, fun y _ => hlam y⟩, hipath_char⟩
  · unfold fwdSet at hy; rw [mem_biUnion] at hy
    obtain ⟨j, hjT, hyj⟩ := hy; rw [mem_range] at hjT; rw [mem_image] at hyj
    obtain ⟨q, hq, rfl⟩ := hyj
    obtain ⟨hh, hnd, hch, hlen, h1, _⟩ := fwdPaths_props G hq
    cases q with
    | nil => simp at hlen
    | cons a t =>
      simp only [List.head?_cons, Option.some.injEq] at hh; subst hh
      cases t with
      | nil => simp at hlen
      | cons b t' =>
        simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at h1
        subst h1
        refine ⟨b :: t', (mem_ipath G).2 ⟨⟨rfl, (List.nodup_cons.1 hnd).2,
          (List.isChain_cons_cons.1 hch).2⟩, fun w hw => ?_⟩, ?_⟩
        · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hw
          unfold fwdSet; rw [mem_biUnion]
          have hidx_le : idx ≤ j := by simp at hlen hidx; omega
          refine ⟨idx, mem_range.2 (by omega), mem_image.2
            ⟨(a :: b :: t').take (idx + 2), fwdPath_take G hq hidx_le, ?_⟩⟩
          have htl : ((a :: b :: t').take (idx + 2)).length = idx + 2 := by
            simp at hlen; simp; omega
          rw [getLastD_eq_getElem_of_len a htl, List.getElem_take]
          rfl
        · rw [getLastD_congr_dflt (List.cons_ne_nil b t') b a]
          simp [List.getLastD_eq_getLast?]
  · obtain ⟨hl1, hq1⟩ := hipath_char γ₁ hγ₁
    obtain ⟨hl2, hq2⟩ := hipath_char γ₂ hγ₂
    have hne1 := ne_nil_of_mem_ipath G hγ₁
    have hne2 := ne_nil_of_mem_ipath G hγ₂
    have hlast' : (p₀ :: γ₁).getLastD p₀ = (p₀ :: γ₂).getLastD p₀ := by
      rw [List.getLastD_eq_getLast?, List.getLast?_cons_of_ne_nil hne1,
        List.getLastD_eq_getLast?, List.getLast?_cons_of_ne_nil hne2]
      simpa [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne1,
        List.getLast?_eq_some_getLast hne2] using hlast
    exact (List.cons.inj (hchk.2.1 _ (by omega) _ (by omega) _ hq1 _ hq2 hlast')).2

/-! ### 3.5 `RegAnchor` and `BatchTreeSpec` -/

/-- Anchor witnessing a regular critical `d`-ary forward subtree of shell depth `D_y` at `p_y → y`
inside a live batch region `I` (`overlap.md:88–95`). -/
def RegAnchor (d : ℕ) (O : Finset V) (R : ℕ) (I : Finset V) (y p_y : V) (D_y : ℕ) : Prop :=
  1 ≤ D_y ∧ D_y ≤ 3 * R ∧ p_y ∈ I ∧ G.Adj p_y y ∧
  ∃ (p_anc v_anc : V) (T_anc d_y : ℕ) (Inc : Finset V),
    G.Adj p_anc v_anc ∧ 1 ≤ d_y ∧ d_y + D_y = T_anc ∧ T_anc ≤ 3 * R ∧
    p_anc ∈ Inc ∧ chkFwd G d O Inc p_anc v_anc (3 * R) ∧
    SCCutsPre.bPlus G d O p_anc v_anc (jHor d R) ≤ ((d : ℝ)⁻¹) ^ (1000 * R) ∧
    ∃ q ∈ SCLarge.fwdPaths G p_anc v_anc d_y,
      q.getLastD p_anc = y ∧ q.getD d_y p_anc = p_y ∧
      fwdSet G p_y y D_y ⊆ I ∧
      (∀ j < D_y - 1, ∀ q' ∈ SCLarge.fwdPaths G p_y y j,
        ∀ z, G.Adj (q'.getLastD p_y) z → z ∈ I) ∧
      (∀ q' ∈ SCLarge.fwdPaths G p_y y (D_y - 1),
        ∀ z ∈ kidsF G (q'.getD (D_y - 1) p_y) (q'.getLastD p_y), z ∉ I)

/-- Stepping from a `RegAnchor` at `p_y → y` (`D_y ≥ 2`) to any forward child `z ∈ kidsF p_y y`
gives a `RegAnchor` at `y → z` with shell depth `D_y - 1`. -/
lemma regAnchor_step {d R : ℕ} {O I : Finset V} {y p_y z : V} {D_y : ℕ}
    (ha : RegAnchor G d O R I y p_y D_y) (hD2 : 2 ≤ D_y) (hz : z ∈ kidsF G p_y y) :
    RegAnchor G d O R I z y (D_y - 1) := by
  obtain ⟨_, hDle, _, hadj_py, p_anc, v_anc, T_anc, d_y, Inc, hadj_anc, hd_pos, hd_sum, hT_le,
    hp_inc, hchk, hbp, q, hq, hqlast, hqprev, hsub, hint, hshell⟩ := ha
  have hz_adj : G.Adj y z := (SimpleGraph.mem_neighborFinset G y z).1 (mem_erase.1 hz).2
  have hz_kids_q : z ∈ kidsF G (q.getD d_y p_anc) (q.getLastD p_anc) := by
    rwa [hqprev, hqlast]
  have hqz : q ++ [z] ∈ SCLarge.fwdPaths G p_anc v_anc (d_y + 1) :=
    fwdPath_extend G hchk hp_inc hq (by omega) hz_kids_q
  have hy_in_I : y ∈ I := hsub (by
    unfold fwdSet; rw [mem_biUnion]
    exact ⟨0, mem_range.2 (by omega), mem_image.2 ⟨[p_y, y], fwdPaths_zero_mem G hadj_py, rfl⟩⟩)
  have hqz_last : (q ++ [z]).getLastD p_anc = z := by simp
  have hqz_prev : (q ++ [z]).getD (d_y + 1) p_anc = y := by
    have hlen := (fwdPaths_props G hq).2.2.2.1
    rw [List.getD_eq_getElem _ _ (by simp [hlen]),
      List.getElem_append_left (by omega : d_y + 1 < q.length),
      ← getLastD_eq_getElem_of_len p_anc hlen, hqlast]
  have hstep_path : ∀ j, j < D_y → ∀ q' ∈ SCLarge.fwdPaths G y z j,
      p_y :: q' ∈ SCLarge.fwdPaths G p_y y (j + 1) ∧
      (p_y :: q').getLastD p_y = q'.getLastD y ∧
      (p_y :: q').getD (j + 1) p_y = q'.getD j y := by
    intro j hj q' hq'
    have hcat1 := fwdPaths_concat G hchk hp_inc hqz (j := j) (by omega)
      (by rwa [hqz_prev, hqz_last])
    -- Now split `q ++ q'.tail` at `d_y` to get `p_y :: q' ∈ fwdPaths G p_y y (j + 1)`!
    have hlen_q := (fwdPaths_props G hq).2.2.2.1
    have hlen_q' := (fwdPaths_props G hq').2.2.2.1
    have hsplit := fwdPaths_split G (i := d_y) (j := j + 1)
      (by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hcat1.1)
    have hq_take : (q ++ q'.tail).take (d_y + 2) = q := List.take_left' hlen_q
    have hq_drop : (q ++ q'.tail).drop d_y = p_y :: q' := by
      have hdrop_q : q.drop d_y = [p_y, y] := by
        apply List.ext_getElem
        · simp [hlen_q]
        · intro idx hi1 hi2
          have hlt2 : idx < 2 := by simpa using hi2
          interval_cases idx
          · simp only [List.getElem_drop, add_zero]
            rw [← List.getD_eq_getElem q p_anc (by omega), hqprev]; rfl
          · rw [List.getElem_drop, ← getLastD_eq_getElem_of_len p_anc hlen_q, hqlast]; rfl
      rw [List.drop_append_of_le_length (by omega : d_y ≤ q.length), hdrop_q]
      cases q' with
      | nil => simp at hlen_q'
      | cons a t =>
        have ha_eq : a = y := Option.some.inj (fwdPaths_props G hq').1
        subst ha_eq; simp
    dsimp only at hsplit
    rw [hq_take, hq_drop, hqprev, hqlast] at hsplit
    refine ⟨hsplit.1, ?_, ?_⟩
    · have hne' : q' ≠ [] := by intro h; rw [h] at hlen_q'; simp at hlen_q'
      rw [List.getLastD_eq_getLast?, List.getLast?_cons_of_ne_nil hne',
        List.getLastD_eq_getLast?]
      cases h : q'.getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.1 h) hne'
      | some w => rfl
    · rw [List.getD_eq_getElem _ _ (by simp [hlen_q']), List.getElem_cons_succ,
        List.getD_eq_getElem _ _ (by omega)]
  refine ⟨by omega, by omega, hy_in_I, hz_adj,
    p_anc, v_anc, T_anc, d_y + 1, Inc, hadj_anc, by omega, by omega, hT_le, hp_inc, hchk, hbp,
    q ++ [z], hqz, hqz_last, hqz_prev, ?_, ?_, ?_⟩
  · intro w hw
    unfold fwdSet at hw; rw [mem_biUnion] at hw
    obtain ⟨j, hj, hwj⟩ := hw; rw [mem_range] at hj; rw [mem_image] at hwj
    obtain ⟨q', hq', rfl⟩ := hwj
    obtain ⟨hp, hlast, _⟩ := hstep_path j (by omega) q' hq'
    exact hsub (by
      unfold fwdSet; rw [mem_biUnion]
      exact ⟨j + 1, mem_range.2 (by omega), mem_image.2 ⟨p_y :: q', hp, hlast⟩⟩)
  · intro j hj q' hq' w hadj_w
    obtain ⟨hp, hlast, _⟩ := hstep_path j (by omega) q' hq'
    exact hint (j + 1) (by omega) (p_y :: q') hp w (by rwa [hlast])
  · intro q' hq' w hw
    obtain ⟨hp, hlast, hprev⟩ := hstep_path (D_y - 1 - 1) (by omega) q' hq'
    have hidx : D_y - 1 - 1 + 1 = D_y - 1 := by omega
    rw [hidx] at hp hprev
    exact hshell (p_y :: q') hp w (by rwa [hprev, hlast])

lemma regAnchor_not_mem_O {d R : ℕ} {O I : Finset V} {y p_y : V} {D_y : ℕ}
    (ha : RegAnchor G d O R I y p_y D_y) : y ∉ O := by
  obtain ⟨_, _, _, _, p_anc, v_anc, T_anc, d_y, Inc, _, hd_pos, hd_sum, hT_le,
    _, hchk, _, q, hq, hqlast, _⟩ := ha
  have := (hchk.2.2 d_y hd_pos (by omega) q hq).1
  rwa [hqlast] at this

lemma regAnchor_deg {d R : ℕ} {O I : Finset V} {y p_y : V} {D_y : ℕ}
    (ha : RegAnchor G d O R I y p_y D_y) : G.degree y = d + 1 := by
  obtain ⟨_, _, _, _, p_anc, v_anc, T_anc, d_y, Inc, _, _, hd_sum, hT_le,
    _, hchk, _, q, hq, hqlast, _⟩ := ha
  have := hchk.1 d_y (by omega) q hq
  rwa [hqlast] at this

lemma regAnchor_kidsF_card {d R : ℕ} {O I : Finset V} {y p_y : V} {D_y : ℕ}
    (ha : RegAnchor G d O R I y p_y D_y) : (kidsF G p_y y).card = d := by
  unfold kidsF
  rw [Finset.card_erase_of_mem ((SimpleGraph.mem_neighborFinset G y p_y).2 ha.2.2.2.1.symm),
    SimpleGraph.card_neighborFinset_eq_degree, regAnchor_deg G ha]
  omega

lemma regAnchor_mem_I {d R : ℕ} {O I : Finset V} {y p_y : V} {D_y : ℕ}
    (ha : RegAnchor G d O R I y p_y D_y) : y ∈ I := by
  obtain ⟨hD1, _, _, hadj_py, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsub, _⟩ := ha
  exact hsub (by
    unfold fwdSet; rw [mem_biUnion]
    exact ⟨0, mem_range.2 (by omega), mem_image.2 ⟨[p_y, y], fwdPaths_zero_mem G hadj_py, rfl⟩⟩)

/-- Unified specification covering live batch trees `bInt`, `(J11)` subtrees `I_w`, and final
forward balls `finInt` (`overlap.md:88–97`). -/
structure BatchTreeSpec (d : ℕ) (lamLo : ℝ) (lam : V → ℝ) (O : Finset V) (R : ℕ) (M : ℝ)
    (I : Finset V) (r : V) (sp : List V) : Prop where
  tree : TreeReg G d lamLo lam I r
  sp_path : sp ∈ ipath G I r
  reg_of_not_sp : ∀ y ∈ I, y ∉ sp →
    ∃ p_y D_y, RegAnchor G d O R I y p_y D_y ∧ ∀ w ∈ sp, w ∉ fwdSet G p_y y D_y
  sp_props : ∀ (k : ℕ) (hk : k + 1 < sp.length),
    sp[k] ∉ O ∧ G.degree sp[k] = d + 1 ∧
    ∀ z, G.Adj sp[k] z → z ≠ sp[k + 1] → (k = 0 ∨ z ≠ sp[k - 1]) →
      z ∈ I ∧ z ∉ sp ∧ ∃ D_z, R ≤ D_z ∧
        RegAnchor G d O R I z sp[k] D_z ∧ ∀ w ∈ sp, w ∉ fwdSet G sp[k] z D_z
  len_bound : ∀ γ ∈ ipath G I r, ((γ.length - 1 : ℕ) : ℝ) ≤ M * (R : ℝ)

/-- In a `BatchTreeSpec`, if `RegAnchor G d O R I y p_y D_y` holds with `r ∉ fwdSet G p_y y D_y`,
then any simple path `γ ∈ ipath G I r` ending at `y` has second-to-last vertex `p_y`. -/
lemma regAnchor_parent_on_path {d R : ℕ} {lamLo M : ℝ} {lam : V → ℝ} {O I : Finset V}
    {r y p_y : V} {D_y : ℕ} {sp : List V}
    (hspec : BatchTreeSpec G d lamLo lam O R M I r sp)
    (ha : RegAnchor G d O R I y p_y D_y) (hr_out : r ∉ fwdSet G p_y y D_y)
    {γ : List V} (hγ : γ ∈ ipath G I r) (hlast : γ.getLastD r = y) :
    2 ≤ γ.length ∧ γ.dropLast.getLastD r = p_y := by
  obtain ⟨γ_p, hγ_p, hγ_p_last⟩ := hspec.tree.conn p_y ha.2.2.1
  -- Show `γ_p` never enters `fwdSet G p_y y D_y`.
  have hγ_p_out : ∀ w ∈ γ_p, w ∉ fwdSet G p_y y D_y := by
    -- Suppose `γ_p` entered `fwdSet G p_y y D_y`; let `j₀` be the first index in `fwdSet`.
    intro w hw hwf
    have hex : ∃ j, ∃ hj : j < γ_p.length, γ_p[j] ∈ fwdSet G p_y y D_y := by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hw
      exact ⟨j, hj, hwf⟩
    let j₀ := Nat.find hex
    obtain ⟨hj₀_lt, hj₀_in⟩ := Nat.find_spec hex
    have hj₀_pos : 1 ≤ j₀ := by
      by_contra h0
      have hj0 : j₀ = 0 := by omega
      have h0eq : γ_p[0]'(by omega) = r := by
        have hh := ((mem_ipath G).1 hγ_p).1.1
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < γ_p.length)] at hh
        exact Option.some.inj hh
      have hj₀_in' : γ_p[0]'(by omega) ∈ fwdSet G p_y y D_y := by
        have heq_el : γ_p[j₀]'hj₀_lt = γ_p[0]'(by omega) := by congr 1
        rwa [heq_el] at hj₀_in
      exact hr_out (h0eq ▸ hj₀_in')
    have hprev_out : γ_p[j₀ - 1]'(by omega) ∉ fwdSet G p_y y D_y := by
      intro hm; exact absurd (Nat.find_min' hex ⟨by omega, hm⟩) (by omega)
    have hadj_j : G.Adj (γ_p[j₀ - 1]'(by omega)) (γ_p[j₀]'hj₀_lt) := by
      have hstep := List.isChain_iff_getElem.1 ((mem_ipath G).1 hγ_p).1.2.2 (j₀ - 1) (by omega)
      have heq_el : γ_p[j₀ - 1 + 1]'(by omega) = γ_p[j₀]'hj₀_lt := by congr 1; omega
      rwa [heq_el] at hstep
    -- Every neighbour in `I` of a vertex in `fwdSet G p_y y D_y` either stays in `fwdSet` or is `p_y` (from `y`).
    obtain ⟨hD1, _, _, hadj_py, p_anc, v_anc, T_anc, d_y, Inc, _, _, hd_sum, hT_le,
      hp_inc, hchk, _, q_y, hq_y, hqy_last, hqy_prev, hsub, hint, hshell⟩ := ha
    unfold fwdSet at hj₀_in; rw [mem_biUnion] at hj₀_in
    obtain ⟨m, hm, hym⟩ := hj₀_in; rw [mem_range] at hm; rw [mem_image] at hym
    obtain ⟨q', hq', hq'last⟩ := hym
    have hq'_full := fwdPaths_concat G hchk hp_inc hq_y (j := m) (by omega)
      (by rwa [hqy_prev, hqy_last])
    -- Check if `γ_p[j₀ - 1]` is `q'.getD m p_y` or in `kidsF`:
    by_cases hprev_eq : γ_p[j₀ - 1]'(by omega) = q'.getD m p_y
    · cases m with
      | zero =>
        have hq'0 := fwdPaths_zero_eq G hq'
        subst hq'0
        simp only [List.getD_cons_zero] at hprev_eq
        -- Then `γ_p[j₀ - 1] = p_y`! Since `γ_p.getLastD r = p_y` and `γ_p.Nodup`, `j₀ - 1 = γ_p.length - 1`, contradicting `j₀ < γ_p.length`!
        have hlast_idx : γ_p[γ_p.length - 1]'(by omega) = p_y := by
          have hne := ne_nil_of_mem_ipath G hγ_p
          have := getLastD_eq_getElem_of_len (q := γ_p) (n := γ_p.length - 1) r (by
            have := List.length_pos_iff.2 hne; omega)
          rw [← this, hγ_p_last]
        have hinj := (List.nodup_iff_injective_getElem.1 ((mem_ipath G).1 hγ_p).1.2.1)
          (a₁ := ⟨j₀ - 1, by omega⟩) (a₂ := ⟨γ_p.length - 1, by omega⟩) (hprev_eq.trans hlast_idx.symm)
        have : j₀ - 1 = γ_p.length - 1 := congrArg Fin.val hinj
        omega
      | succ m1 =>
        obtain ⟨hdl', hdl'_last⟩ := fwdPath_dropLast G hq'
        apply hprev_out
        rw [hprev_eq, ← hdl'_last]
        unfold fwdSet; rw [mem_biUnion]
        exact ⟨m1, mem_range.2 (by omega), mem_image.2 ⟨q'.dropLast, hdl', rfl⟩⟩
    · -- Otherwise `γ_p[j₀ - 1] ∈ kidsF G (q'.getD m p_y) (q'.getLastD p_y)`!
      have hzkids : γ_p[j₀ - 1]'(by omega) ∈ kidsF G (q'.getD m p_y) (q'.getLastD p_y) := by
        unfold kidsF; rw [mem_erase, SimpleGraph.mem_neighborFinset]
        exact ⟨hprev_eq, by rw [hq'last]; exact hadj_j.symm⟩
      by_cases hm_last : m = D_y - 1
      · subst hm_last
        exact hshell q' hq' _ hzkids (((mem_ipath G).1 hγ_p).2 _ (List.getElem_mem (by omega)))
      · apply hprev_out
        have hext_full := fwdPath_extend G hchk hp_inc hq'_full.1 (by omega) (by
          rw [hq'_full.2.2, hq'_full.2.1, hqy_prev]; exact hzkids)
        have hlen_qy := (fwdPaths_props G hq_y).2.2.2.1
        have hsplit := fwdPaths_split G (i := d_y) (j := m + 1)
          (by simpa [Nat.add_assoc] using hext_full)
        have hq_take : ((q_y.dropLast ++ q'.tail) ++ [γ_p[j₀ - 1]'(by omega)]).take (d_y + 2) = q_y := by
          have h1 : (q_y.dropLast ++ q'.tail).length = d_y + m + 2 := (fwdPaths_props G hq'_full.1).2.2.2.1
          rw [List.take_append_of_le_length (by omega)]
          have hpref : q_y <+: q_y.dropLast ++ q'.tail := by
            have hq'1 := (fwdPaths_props G hq').2.2.2.2.1
            have hlen_q' := (fwdPaths_props G hq').2.2.2.1
            have hq_ne : q_y ≠ [] := by intro h; rw [h] at hlen_qy; simp at hlen_qy
            cases hqt : q'.tail with
            | nil =>
              cases q' with
              | nil => simp at hlen_q'
              | cons a t => simp at hqt; rw [hqt] at hlen_q'; simp at hlen_q'
            | cons b t' =>
              have hb : b = y := by
                cases q' with
                | nil => simp at hlen_q'
                | cons a t =>
                  simp only [List.tail_cons] at hqt; rw [hqt] at hq'1; exact Option.some.inj hq'1
              rcases hb.symm with rfl
              have hqy_eq : q_y.dropLast ++ [y] = q_y := by
                have : y = q_y.getLast hq_ne := by
                  rw [← hqy_last, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hq_ne]; rfl
                rw [this, List.dropLast_append_getLast hq_ne]
              exact ⟨t', by rw [← hqy_eq]; simp⟩
          obtain ⟨rest, hrest⟩ := hpref
          rw [← hrest, List.take_left' hlen_qy]
        dsimp only at hsplit
        rw [← List.append_assoc, hq_take, hqy_prev, hqy_last] at hsplit
        unfold fwdSet; rw [mem_biUnion]
        refine ⟨m + 1, mem_range.2 (by omega), mem_image.2 ⟨_, hsplit.1, ?_⟩⟩
        rw [hsplit.2]; simp
  have hy_in_fwd : y ∈ fwdSet G p_y y D_y := by
    unfold fwdSet; rw [mem_biUnion]
    exact ⟨0, mem_range.2 (by have := ha.1; omega), mem_image.2 ⟨[p_y, y], fwdPaths_zero_mem G ha.2.2.2.1, rfl⟩⟩
  have hy_not_γp : y ∉ γ_p := fun h => hγ_p_out y h hy_in_fwd
  have hγ_eq : γ = γ_p ++ [y] := by
    have hmem := append_mem_ipath G hγ_p (regAnchor_mem_I G ha) hy_not_γp (by rw [hγ_p_last]; exact ha.2.2.2.1)
    exact hspec.tree.uniq γ hγ (γ_p ++ [y]) hmem (by rw [hlast]; simp)
  rw [hγ_eq]
  have hne := ne_nil_of_mem_ipath G hγ_p
  refine ⟨by have := List.length_pos_iff.2 hne; simp; omega, ?_⟩
  rw [List.dropLast_concat]; exact hγ_p_last

/-! ### 3.6 Instantiating `BatchTreeSpec` for `bInt`, `I_w`, and `finInt` -/

lemma prd_mem_inc_gen {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {a₀ x : V} (hadj : G.Adj a₀ x)
    {M k' : ℕ} (hk' : k' ≤ nBat R θ) {u : List V} (hu : u ∈ rtPre G a₀ x M)
    (hM : (if k' = nBat R θ then totLen θ else (batAt R θ k').start) ≤ M) :
    prd a₀ u (if k' = nBat R θ then totLen θ else (batAt R θ k').start) ∈
      insert a₀ (retInt G R θ a₀ x u k') := by
  have hc := batches_contig hc0 hR hθ
  have hnb : (batches R θ).length = nBat R θ := rfl
  cases k' with
  | zero =>
    by_cases h0n : 0 = nBat R θ
    · have htot0 : totLen θ = 0 := by
        have hnil : batches R θ = [] := List.eq_nil_of_length_eq_zero h0n.symm
        rw [hnil] at hc; exact hc.symm
      simp [h0n, htot0, prd]
    · have h0 : (batAt R θ 0).start = 0 := by
        rw [batAt_eq_getElem R θ (by omega)]; exact hc.head_start (by omega)
      simp [h0n, h0, prd]
  | succ k'' =>
    have hk''n : k'' < nBat R θ := by omega
    have hbnd := batAt_bounds hc0 hR hθ hk''n
    have hst_eq : (if k'' + 1 = nBat R θ then totLen θ else (batAt R θ (k'' + 1)).start) =
        (batAt R θ k'').start + (batAt R θ k'').len := by
      split_ifs with heq
      · have hlast := hc.last_end (by omega : 0 < (batches R θ).length)
        rw [batAt_eq_getElem R θ hk''n]
        have heq_b : (batches R θ)[k'']'hk''n = (batches R θ)[(batches R θ).length - 1]'(by omega) := by
          congr 1; omega
        rw [heq_b]
        exact hlast.symm
      · rw [batAt_eq_getElem R θ hk''n, batAt_eq_getElem R θ (by omega)]
        exact (hc.step k'' (by omega)).symm
    rw [hst_eq] at hM ⊢
    apply Finset.mem_insert_of_mem
    unfold retInt; rw [Finset.mem_biUnion]
    refine ⟨k'', Finset.mem_range.2 (Nat.lt_succ_self _), Finset.mem_sdiff.2 ⟨?_, ?_⟩⟩
    · obtain ⟨_, _, _, hlen, _⟩ := rtPre_props G hu
      unfold fwdSet; rw [Finset.mem_biUnion]
      refine ⟨(batAt R θ k'').len - 1, Finset.mem_range.2 (by omega), Finset.mem_image.2
        ⟨routeSeg a₀ u (batAt R θ k'').start ((batAt R θ k'').len - 1),
          routeSeg_mem_fwdPaths G hadj hu (by omega), ?_⟩⟩
      rw [routeSeg_getLastD (x := x) hlen (by omega), vtx_eq_getElem (by omega),
        prd_eq_getElem (by omega) (by omega)]
      congr 1; omega
    · intro hmem
      unfold fwdSet at hmem; rw [Finset.mem_biUnion] at hmem
      obtain ⟨j, _, hjmem⟩ := hmem; rw [Finset.mem_image] at hjmem
      obtain ⟨q, hq, hqlast⟩ := hjmem
      obtain ⟨hqhead, hqnd, _, hqlen, _, _⟩ := fwdPaths_props G hq
      have hq0 : q[0]'(by omega) = prd a₀ u ((batAt R θ k'').start + (batAt R θ k'').len) := by
        rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < q.length)] at hqhead
        exact Option.some.inj hqhead
      have hql : q[j + 1]'(by omega) = prd a₀ u ((batAt R θ k'').start + (batAt R θ k'').len) := by
        rwa [getLastD_eq_getElem_of_len _ hqlen] at hqlast
      have hinj := (List.nodup_iff_injective_getElem.1 hqnd)
        (a₁ := ⟨j + 1, by omega⟩) (a₂ := ⟨0, by omega⟩) (hql.trans hq0.symm)
      simp at hinj

lemma getElem_take_pred_eq_cons {α : Type*} (a : α) (t : List α) (s : ℕ)
    (hs0 : s ≠ 0) (hs : s ≤ t.length) :
    (t.take s)[s - 1]'(by simp [Nat.min_eq_left hs]; omega) = (a :: t)[s]'(by simp; omega) := by
  cases s with
  | zero => exact absurd rfl hs0
  | succ s' => simp

lemma getElem_mem_take_tail {α : Type*} {u : List α} {M t : ℕ} (hlen : u.length = M + 1)
    (ht1 : 1 ≤ t) (htM : t ≤ M) : u[t]'(by omega) ∈ (u.take (M + 1)).tail := by
  cases u with
  | nil => simp at hlen
  | cons a tl =>
    have htl : tl.length = M := by simp at hlen; omega
    simp only [List.take_succ_cons, List.tail_cons]
    have h1 : (tl.take M)[t - 1]'(by simp [htl]; omega) =
        (tl.take t)[t - 1]'(by simp [Nat.min_eq_left (by omega : t ≤ tl.length)]; omega) := by
      rw [List.getElem_take, List.getElem_take]
    rw [← getElem_take_pred_eq_cons a tl t (by omega) (by omega), ← h1]
    exact List.getElem_mem _

/-- Helper: `bPlus` bound extracted from `chkAt` (both `k' = 0` and `k' > 0`). -/
lemma chkAt_bPlus_le {d : ℕ} {c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 1 ≤ R)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R) {O : Finset V} {W : V → ℝ}
    {a₀ x : V} {k' M : ℕ} (hk' : k' < nBat R θ) {u : List V} (hu : u ∈ rtPre G a₀ x M)
    (hM : (batAt R θ k').start ≤ M)
    (hchk : chkAt G d c0 W O R θ a₀ x u k') :
    SCCutsPre.bPlus G d O (prd a₀ u (batAt R θ k').start) (vtx x u (batAt R θ k').start) (jHor d R) ≤
      ((d : ℝ)⁻¹) ^ (1000 * R) := by
  have hJ1 := hchk.2.1.2
  by_cases hst0 : (batAt R θ k').start = 0
  · simpa [hst0] using hJ1
  · simp only [hst0, decide_false, Bool.false_eq_true, ↓reduceIte, SCCutsPre.bDart] at hJ1
    have hv_notO : vtx x u (batAt R θ k').start ∉ O := by
      obtain ⟨_, _, _, hlen, _⟩ := rtPre_props G hu
      have hpre := hchk.1
      unfold chkPre at hpre
      apply hpre
      have hmem : u[(batAt R θ k').start]'(by omega) ∈ (u.take ((batAt R θ k').start + 1)).tail := by
        cases u with
        | nil => simp at hlen
        | cons a t =>
          simp only [List.take_succ_cons, List.tail_cons]
          have hst_t : (batAt R θ k').start ≤ t.length := by simp at hlen; omega
          rw [← getElem_take_pred_eq_cons a t (batAt R θ k').start hst0 hst_t]
          exact List.getElem_mem _
      rwa [vtx_eq_getElem (by omega)]
    rwa [if_neg hv_notO] at hJ1

/-- Helper: `bPlus` bound extracted from `chkFin`. -/
lemma chkFin_bPlus_le {d : ℕ} {c0 : ℝ} {K R : ℕ} {θ : RPar K (nbMax c0)}
    {O : Finset V} {W : V → ℝ} {a₀ x : V} {u : List V} (hu : u ∈ rtPre G a₀ x (totLen θ))
    (hchk : chkFin G d c0 W O R θ a₀ x u) :
    SCCutsPre.bPlus G d O (prd a₀ u (totLen θ)) (vtx x u (totLen θ)) (jHor d R) ≤
      ((d : ℝ)⁻¹) ^ (1000 * R) := by
  have hJ1 := hchk.2.1.2
  by_cases htot0 : totLen θ = 0
  · simpa [htot0] using hJ1
  · simp only [htot0, decide_false, Bool.false_eq_true, ↓reduceIte, SCCutsPre.bDart] at hJ1
    have hv_notO : vtx x u (totLen θ) ∉ O := by
      obtain ⟨_, _, _, hlen, _⟩ := rtPre_props G hu
      apply hchk.1
      cases u with
      | nil => simp at hlen
      | cons a t =>
        simp only [List.take_succ_cons, List.tail_cons]
        have htot_t : totLen θ ≤ t.length := by simp at hlen; omega
        rw [vtx_eq_getElem (by omega), ← getElem_take_pred_eq_cons a t (totLen θ) htot0 htot_t]
        exact List.getElem_mem _
    rwa [if_neg hv_notO] at hJ1

/-- Helper: `finInt` satisfies `BatchTreeSpec` with trivial spine `[r_fin]`. -/
lemma finInt_spec {d : ℕ} {lamLo Cb c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 2 ≤ R)
    {lam : V → ℝ} {O : Finset V} {W : V → ℝ} {a₀ x : V}
    (hRow : RowOK G d lamLo Cb lam O W a₀ x)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {u : List V} (hu : u ∈ rtPre G a₀ x (totLen θ))
    (hfin : chkFin G d c0 W O R θ a₀ x u) :
    BatchTreeSpec G d lamLo lam O R 3 (finInt G R θ a₀ x u) (vtx x u (totLen θ))
      [vtx x u (totLen θ)] := by
  set p := prd a₀ u (totLen θ) with hpdef
  set r := vtx x u (totLen θ) with hrdef
  set Inc := insert a₀ (retInt G R θ a₀ x u (nBat R θ)) with hIncdef
  have hadj : G.Adj p r := rtPre_adj_prd_vtx G hRow.dart hu le_rfl
  have hp_inc : p ∈ Inc := by
    have := prd_mem_inc_gen G hc0 (by omega) hθ hRow.dart (k' := nBat R θ) le_rfl hu (by simp)
    simpa [hpdef, hIncdef] using this
  have hchk : chkFwd G d O Inc p r (3 * R) := hfin.2.2
  have hbp : SCCutsPre.bPlus G d O p r (jHor d R) ≤ ((d : ℝ)⁻¹) ^ (1000 * R) :=
    chkFin_bPlus_le G hu hfin
  obtain ⟨hTree, hchar⟩ := fwdSet_tree_reg G (T := R) hchk hp_inc hadj (by omega) (by omega) hRow.lam_ok
  refine
    { tree := hTree
      sp_path := singleton_mem_ipath G hTree.root_mem
      reg_of_not_sp := fun y hy hy_ne => ?_
      sp_props := fun k hk => by simp at hk
      len_bound := fun γ hγ => ?_ }
  · have hy_ne_r : y ≠ r := by simpa using hy_ne
    unfold finInt fwdSet at hy; rw [mem_biUnion] at hy
    obtain ⟨d_y, hd_y, hyd⟩ := hy; rw [mem_range] at hd_y; rw [mem_image] at hyd
    obtain ⟨q, hq, hqlast⟩ := hyd
    change q ∈ SCLarge.fwdPaths G p r d_y at hq
    change q.getLastD p = y at hqlast
    have hd_pos : 1 ≤ d_y := by
      by_contra h0
      have hd0 : d_y = 0 := by omega
      subst hd0
      have hq0 := fwdPaths_zero_eq G hq; subst hq0
      exact hy_ne_r hqlast.symm
    set p_y := q.getD d_y p with hpydef
    have hpy_in : p_y ∈ finInt G R θ a₀ x u := by
      cases hd1 : d_y with
      | zero => omega
      | succ d1 =>
        subst hd1
        obtain ⟨hdl, hdl_last⟩ := fwdPath_dropLast G hq
        unfold finInt fwdSet; rw [mem_biUnion]
        exact ⟨d1, mem_range.2 (by omega), mem_image.2 ⟨q.dropLast, hdl, hdl_last⟩⟩
    have hadj_py : G.Adj p_y y := by rw [← hqlast, hpydef]; exact (fwdPaths_props G hq).2.2.2.2.2
    have hsub_fwd : fwdSet G p_y y (R - d_y) ⊆ finInt G R θ a₀ x u := by
      intro w hw
      have h1 := (fwdSet_subtree_iff G hchk hp_inc (q₀ := q) (i := d_y) (T := R) hq (by omega) (by omega)).1
        (by rw [← hpydef, hqlast]; exact hw)
      obtain ⟨j, hjR, q2, hq2, _, rfl⟩ := h1
      unfold finInt fwdSet; rw [mem_biUnion]
      exact ⟨j, mem_range.2 hjR, mem_image.2 ⟨q2, hq2, rfl⟩⟩
    refine ⟨p_y, R - d_y, ⟨by omega, by omega, hpy_in, hadj_py,
      p, r, R, d_y, Inc, hadj, hd_pos, by omega, by omega, hp_inc, hchk, hbp,
      q, hq, hqlast, rfl, hsub_fwd, ?_, ?_⟩, ?_⟩
    · -- interior vertices at depth `< R - d_y - 1` have all neighbours in `finInt`
      intro j hj q' hq' z hadj_z
      have hcat := fwdPaths_concat G hchk hp_inc hq (j := j) (by omega) (by rw [← hpydef, hqlast]; exact hq')
      by_cases hz_prev : z = q'.getD j p_y
      · cases j with
        | zero =>
          have hq'0 := fwdPaths_zero_eq G hq'; subst hq'0
          simpa using hz_prev ▸ hpy_in
        | succ j1 =>
          obtain ⟨hdl', hdl'_last⟩ := fwdPath_dropLast G hq'
          exact hsub_fwd (by
            unfold fwdSet; rw [mem_biUnion]
            exact ⟨j1, mem_range.2 (by omega), mem_image.2 ⟨q'.dropLast, hdl', hdl'_last.trans hz_prev.symm⟩⟩)
      · have hzkids : z ∈ kidsF G ((q.dropLast ++ q'.tail).getD (d_y + j) p)
            ((q.dropLast ++ q'.tail).getLastD p) := by
          unfold kidsF; rw [hcat.2.2, hcat.2.1, ← hpydef, mem_erase, SimpleGraph.mem_neighborFinset]
          exact ⟨hz_prev, hadj_z⟩
        have hext := fwdPath_extend G hchk hp_inc hcat.1 (by omega) hzkids
        unfold finInt fwdSet; rw [mem_biUnion]
        exact ⟨d_y + j + 1, mem_range.2 (by omega), mem_image.2 ⟨_, hext, by simp⟩⟩
    · -- shell-adjacent vertices at depth `R - d_y - 1` have forward children outside `finInt`
      intro q' hq' z hz hzin
      have hcat := fwdPaths_concat G hchk hp_inc hq (j := R - d_y - 1) (by omega)
        (by rw [← hpydef, hqlast]; exact hq')
      have hzkids : z ∈ kidsF G ((q.dropLast ++ q'.tail).getD (d_y + (R - d_y - 1)) p)
          ((q.dropLast ++ q'.tail).getLastD p) := by
        rw [hcat.2.2, hcat.2.1, ← hpydef]; exact hz
      have hext := fwdPath_extend G hchk hp_inc hcat.1 (by omega) hzkids
      unfold finInt fwdSet at hzin; rw [mem_biUnion] at hzin
      obtain ⟨j', hj'R, hzj'⟩ := hzin; rw [mem_range] at hj'R; rw [mem_image] at hzj'
      obtain ⟨q2, hq2, hq2last⟩ := hzj'
      have heq := hchk.2.1 (d_y + (R - d_y - 1) + 1) (by omega) j' (by omega) _ hext q2 hq2 (by simpa using hq2last.symm)
      have hl1 := (fwdPaths_props G hext).2.2.2.1
      have hl2 := (fwdPaths_props G hq2).2.2.2.1
      have := congrArg List.length heq
      omega
    · intro w hw hwf
      simp only [List.mem_singleton] at hw; subst hw
      have h1 := (fwdSet_subtree_iff G hchk hp_inc (q₀ := q) (i := d_y) (T := R) hq (by omega) (by omega)).1
        (by rw [← hpydef, hqlast]; exact hwf)
      obtain ⟨j, hjR, q2, hq2, hpref, hq2last⟩ := h1
      have heq := hchk.2.1 j (by omega) 0 (by omega) q2 hq2 [p, r] (fwdPaths_zero_mem G hadj) hq2last
      have hlen2 := hpref.length_le
      have hlenq := (fwdPaths_props G hq).2.2.2.1
      rw [heq] at hlen2; simp [hlenq] at hlen2; omega
  · have h1 := (hchar γ hγ).1
    have : ((γ.length - 1 : ℕ) : ℝ) ≤ (R : ℝ) := by exact_mod_cast (le_of_lt h1)
    linarith

/-- Helper: `(J11)` descendant subtree `I_w` satisfies `BatchTreeSpec` with trivial spine `[r_w]`. -/
lemma Iw_spec {d : ℕ} {lamLo Cb c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 2 ≤ R)
    {lam : V → ℝ} {O : Finset V} {W : V → ℝ} {a₀ x : V}
    (hRow : RowOK G d lamLo Cb lam O W a₀ x)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {k : ℕ} (hk : k < nBat R θ)
    {u : List V} (hu : u ∈ rtPre G a₀ x (batAt R θ k).start)
    (hlive : liveAt G d c0 W O R θ a₀ x u k)
    {i : ℕ} (hi : i ∈ Icc 1 (batAt R θ k).len)
    {w : List V} (hw : w ∈ extSet G a₀ x u i) :
    let st := (batAt R θ k).start
    let r_w := vtx x w (st + i)
    let I_w := fwdSet G (vtx x w (st + i - 1)) r_w ((batAt R θ k).dep - i)
    BatchTreeSpec G d lamLo lam O R 3 I_w r_w [r_w] := by
  dsimp only
  set st := (batAt R θ k).start with hstdef
  set T_k := (batAt R θ k).dep with hTkdef
  set p_k := prd a₀ u st with hpkdef
  set r_b := vtx x u st with hrbdef
  set Inc_k := insert a₀ (retInt G R θ a₀ x u k) with hInckdef
  have hbnd := batAt_bounds hc0 (by omega) hθ hk
  have hi1 : 1 ≤ i := (mem_Icc.1 hi).1
  have hilen : i ≤ (batAt R θ k).len := (mem_Icc.1 hi).2
  have hu_len : u.length = st + 1 := (rtPre_props G hu).2.2.2.1
  have hw_rt : w ∈ rtPre G a₀ x (st + i) := by
    unfold extSet at hw; rw [mem_filter] at hw; simpa [hu_len] using hw.1
  have hu_pref_w : u <+: w := (mem_filter.1 hw).2
  have hchk_k : chkAt G d c0 W O R θ a₀ x u k := hlive k le_rfl
  have hfwd_k : chkFwd G d O Inc_k p_k r_b (3 * R) := hchk_k.2.2
  have hbp_k : SCCutsPre.bPlus G d O p_k r_b (jHor d R) ≤ ((d : ℝ)⁻¹) ^ (1000 * R) :=
    chkAt_bPlus_le G hc0 (by omega) hθ hk hu le_rfl hchk_k
  have hadj_k : G.Adj p_k r_b := rtPre_adj_prd_vtx G hRow.dart hu le_rfl
  have hpk_inc : p_k ∈ Inc_k := by
    have := prd_mem_inc_gen G hc0 (by omega) hθ hRow.dart (k' := k) (le_of_lt hk) hu
      (by simp [Nat.ne_of_lt hk, hstdef])
    simpa [Nat.ne_of_lt hk, hpkdef, hInckdef] using this
  -- `routeSeg a₀ w st i` is a forward path of length `i` from `p_k → r_b` ending at `r_w` with prev `vtx x w (st + i - 1)`.
  have hvtx_u_w : ∀ t ≤ st, vtx x w t = vtx x u t := fun t ht => by
    obtain ⟨suf, rfl⟩ := hu_pref_w
    rw [vtx_eq_getElem (by simp [hu_len]; omega), List.getElem_append_left (by omega),
      vtx_eq_getElem (by omega)]
  have hw_len := (rtPre_props G hw_rt).2.2.2.1
  have hprd_u_w : prd a₀ w st = p_k := by
    by_cases hst0 : st = 0
    · simp [hst0, prd, hpkdef]
    · rw [hpkdef, prd_eq_getElem (by omega) (by omega), prd_eq_getElem (by omega) (by omega)]
      obtain ⟨suf, rfl⟩ := hu_pref_w
      exact List.getElem_append_left (by omega)
  set q_w := routeSeg a₀ w st i with hqwdef
  have hqw_mem : q_w ∈ SCLarge.fwdPaths G p_k r_b i := by
    have h := routeSeg_mem_fwdPaths G hRow.dart hw_rt (t₀ := st) (j := i) le_rfl
    rwa [hprd_u_w, hvtx_u_w st le_rfl] at h
  have hqw_last : q_w.getLastD p_k = vtx x w (st + i) := routeSeg_getLastD hw_len le_rfl p_k
  have hqw_prev : q_w.getD i p_k = vtx x w (st + i - 1) := by
    have h := routeSeg_prev (a₀ := a₀) (x := x) hw_len (t₀ := st) (j := i) le_rfl p_k
    rw [prd_eq_getElem (by omega) (by omega), ← vtx_eq_getElem (by omega)] at h
    exact h
  set p_w := vtx x w (st + i - 1) with hpwdef
  set r_w := vtx x w (st + i) with hrwdef
  set I_w := fwdSet G p_w r_w (T_k - i) with hIwdef
  have hadj_pw : G.Adj p_w r_w := by rw [← hqw_prev, ← hqw_last]; exact (fwdPaths_props G hqw_mem).2.2.2.2.2
  -- Show `chkFwd` transfers to `p_w → r_w` (for `fwdSet_tree_reg`): actually we can build `TreeReg` directly via `fwdPaths_concat`!
  have hsub_Iw : ∀ j < T_k - i, ∀ q' ∈ SCLarge.fwdPaths G p_w r_w j,
      q_w.dropLast ++ q'.tail ∈ SCLarge.fwdPaths G p_k r_b (i + j) := fun j hj q' hq' =>
    (fwdPaths_concat G hfwd_k hpk_inc hqw_mem (j := j) (by omega) (by rwa [hqw_prev, hqw_last])).1
  -- Build a fake `Inc_w`? No, prove `TreeReg` for `I_w` directly using `fwdSet_tree_reg` on `F_k` + subtree restriction!
  -- Actually `chkFwd G d O (insert p_w ∅) p_w r_w (T_k - i)`? Wait: `p_w` is at depth `i - 1`, and for `j ≥ 1`, `q' ∈ fwdPaths G p_w r_w j` has `q_full ∈ fwdPaths G p_k r_b (i + j)` (`i + j ≥ i + 1`), so `q_full` is NOT adjacent to `q_w.dropLast` (which has depth `i - 1`!) by `fwdPath_no_extra_edge`!
  have hchk_w : chkFwd G d O {p_w} p_w r_w (T_k - i) := by
    refine ⟨fun j hj q' hq' => ?_, fun j hj j' hj' q1 hq1 q2 hq2 hlast => ?_,
      fun j hj1 hj2 q' hq' => ?_⟩
    · have hcat := fwdPaths_concat G hfwd_k hpk_inc hqw_mem (j := j) (by omega) (by rwa [hqw_prev, hqw_last])
      have hdeg := hfwd_k.1 (i + j) (by omega) _ hcat.1
      rwa [hcat.2.1, hqw_prev] at hdeg
    · have hc1 := fwdPaths_concat G hfwd_k hpk_inc hqw_mem (j := j) (by omega) (by rwa [hqw_prev, hqw_last])
      have hc2 := fwdPaths_concat G hfwd_k hpk_inc hqw_mem (j := j') (by omega) (by rwa [hqw_prev, hqw_last])
      have heq := hfwd_k.2.1 (i + j) (by omega) (i + j') (by omega) _ hc1.1 _ hc2.1 (by
        rw [hc1.2.1, hc2.2.1, hqw_prev]; exact hlast)
      have htail : q1.tail = q2.tail := List.append_cancel_left heq
      have hh1 := (fwdPaths_props G hq1).1
      have hh2 := (fwdPaths_props G hq2).1
      cases q1 <;> cases q2 <;> simp at hh1 hh2 htail
      rw [hh1, hh2, htail]
    · have hcat := fwdPaths_concat G hfwd_k hpk_inc hqw_mem (j := j) (by omega) (by rwa [hqw_prev, hqw_last])
      have hnotO := (hfwd_k.2.2 (i + j) (by omega) (by omega) _ hcat.1).1
      rw [hcat.2.1, hqw_prev] at hnotO
      refine ⟨hnotO, ?_, ?_⟩
      · intro hmem
        simp only [mem_singleton] at hmem
        obtain ⟨hh', hnd', _, hlen', _, _⟩ := fwdPaths_props G hq'
        have h0 : q'[0]'(by omega) = p_w := by
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < q'.length)] at hh'
          exact Option.some.inj hh'
        have hl : q'[j + 1]'(by omega) = p_w := by rwa [← getLastD_eq_getElem_of_len p_w hlen']
        have hinj := (List.nodup_iff_injective_getElem.1 hnd')
          (a₁ := ⟨j + 1, by omega⟩) (a₂ := ⟨0, by omega⟩) (hl.trans h0.symm)
        simp at hinj
      · intro y hy hadj_y
        simp only [mem_singleton] at hy; subst hy
        -- `q_w.dropLast ∈ fwdPaths G p_k r_b (i - 1)` ends at `p_w`; `hcat.1` has depth `i + j ≥ i + 1`.
        have hqw_dl : q_w.dropLast ∈ SCLarge.fwdPaths G p_k r_b (i - 1) ∧
            q_w.dropLast.getLastD p_k = p_w := by
          cases hi' : i with
          | zero => omega
          | succ i1 =>
            subst hi'
            obtain ⟨hdl, hdl_last⟩ := fwdPath_dropLast G hqw_mem
            exact ⟨hdl, hdl_last.trans hqw_prev⟩
        have hadj_full : G.Adj (q_w.dropLast.getLastD p_k) ((q_w.dropLast ++ q'.tail).getLastD p_k) := by
          rw [hqw_dl.2, hcat.2.1, hqw_prev]; exact hadj_y.symm
        rcases fwdPath_no_extra_edge G hfwd_k hpk_inc hqw_dl.1 (by omega) hcat.1 (by omega) hadj_full with
          ⟨_, heq⟩ | heq
        · have hl1 := (fwdPaths_props G hcat.1).2.2.2.1
          have hl2 := (fwdPaths_props G hqw_dl.1).2.2.2.1
          have := congrArg List.length heq
          simp [hl1, hl2] at this; omega
        · have hl1 := (fwdPaths_props G hcat.1).2.2.2.1
          have hl2 := (fwdPaths_props G hqw_dl.1).2.2.2.1
          have := congrArg List.length heq
          simp [hl1, hl2] at this; omega
  obtain ⟨hTree, hchar⟩ := fwdSet_tree_reg G hchk_w (mem_singleton_self p_w) hadj_pw
    (by omega) le_rfl hRow.lam_ok
  refine
    { tree := hTree
      sp_path := singleton_mem_ipath G hTree.root_mem
      reg_of_not_sp := fun y hy hy_ne => ?_
      sp_props := fun k' hk' => by simp at hk'
      len_bound := fun γ hγ => ?_ }
  · have hy_ne_r : y ≠ r_w := by simpa using hy_ne
    unfold I_w fwdSet at hy; rw [mem_biUnion] at hy
    obtain ⟨m, hm, hym⟩ := hy; rw [mem_range] at hm; rw [mem_image] at hym
    obtain ⟨q', hq', hq'last⟩ := hym
    have hm_pos : 1 ≤ m := by
      by_contra h0
      have hm0 : m = 0 := by omega
      subst hm0; rw [fwdPaths_zero_eq G hq'] at hq'last; exact hy_ne_r hq'last.symm
    set p_y := q'.getD m p_w with hpydef
    have hpy_in : p_y ∈ I_w := by
      cases hm1 : m with
      | zero => omega
      | succ m1 =>
        subst hm1
        obtain ⟨hdl, hdl_last⟩ := fwdPath_dropLast G hq'
        unfold I_w fwdSet; rw [mem_biUnion]
        exact ⟨m1, mem_range.2 (by omega), mem_image.2 ⟨q'.dropLast, hdl, hdl_last⟩⟩
    have hadj_py : G.Adj p_y y := by rw [← hq'last, hpydef]; exact (fwdPaths_props G hq').2.2.2.2.2
    have hcat_y := fwdPaths_concat G hfwd_k hpk_inc hqw_mem (j := m) (by omega)
      (by rw [hqw_prev, hqw_last]; exact hq')
    have hsub_fwd : fwdSet G p_y y (T_k - i - m) ⊆ I_w := by
      intro v hv
      have h1 := (fwdSet_subtree_iff G hchk_w (mem_singleton_self p_w) (q₀ := q') (i := m)
        (T := T_k - i) hq' (by omega) le_rfl).1 (by rw [← hpydef, hq'last]; exact hv)
      obtain ⟨j, hjT, q2, hq2, _, rfl⟩ := h1
      unfold I_w fwdSet; rw [mem_biUnion]
      exact ⟨j, mem_range.2 hjT, mem_image.2 ⟨q2, hq2, rfl⟩⟩
    refine ⟨p_y, T_k - i - m, ⟨by omega, by omega, hpy_in, hadj_py,
      p_k, r_b, T_k, i + m, Inc_k, hadj_k, by omega, by omega, hbnd.2.2.2, hpk_inc, hfwd_k, hbp_k,
      q_w.dropLast ++ q'.tail, hcat_y.1, by rw [hcat_y.2.1, hqw_prev]; exact hq'last,
      by rw [hcat_y.2.2, hqw_prev], hsub_fwd, ?_, ?_⟩, ?_⟩
    · intro j hj q2 hq2 z hadj_z
      have hcat2 := fwdPaths_concat G hchk_w (mem_singleton_self p_w) hq' (j := j) (by omega)
        (by rw [← hpydef, hq'last]; exact hq2)
      by_cases hz_prev : z = q2.getD j p_y
      · cases j with
        | zero =>
          rw [fwdPaths_zero_eq G hq2] at hz_prev; simpa using hz_prev ▸ hpy_in
        | succ j1 =>
          obtain ⟨hdl2, hdl2_last⟩ := fwdPath_dropLast G hq2
          exact hsub_fwd (by
            unfold fwdSet; rw [mem_biUnion]
            exact ⟨j1, mem_range.2 (by omega), mem_image.2 ⟨q2.dropLast, hdl2, hdl2_last.trans hz_prev.symm⟩⟩)
      · have hzkids : z ∈ kidsF G ((q'.dropLast ++ q2.tail).getD (m + j) p_w)
            ((q'.dropLast ++ q2.tail).getLastD p_w) := by
          unfold kidsF; rw [hcat2.2.2, hcat2.2.1, ← hpydef, mem_erase, SimpleGraph.mem_neighborFinset]
          exact ⟨hz_prev, hadj_z⟩
        have hext := fwdPath_extend G hchk_w (mem_singleton_self p_w) hcat2.1 (by omega) hzkids
        unfold I_w fwdSet; rw [mem_biUnion]
        exact ⟨m + j + 1, mem_range.2 (by omega), mem_image.2 ⟨_, hext, by simp⟩⟩
    · intro q2 hq2 z hz hzin
      have hcat2 := fwdPaths_concat G hchk_w (mem_singleton_self p_w) hq' (j := T_k - i - m - 1)
        (by omega) (by rw [← hpydef, hq'last]; exact hq2)
      have hzkids : z ∈ kidsF G ((q'.dropLast ++ q2.tail).getD (m + (T_k - i - m - 1)) p_w)
          ((q'.dropLast ++ q2.tail).getLastD p_w) := by
        rw [hcat2.2.2, hcat2.2.1, ← hpydef]; exact hz
      have hext := fwdPath_extend G hchk_w (mem_singleton_self p_w) hcat2.1 (by omega) hzkids
      unfold I_w fwdSet at hzin; rw [mem_biUnion] at hzin
      obtain ⟨j', hj', hzj'⟩ := hzin; rw [mem_range] at hj'; rw [mem_image] at hzj'
      obtain ⟨q3, hq3, hq3last⟩ := hzj'
      have heq := hchk_w.2.1 (m + (T_k - i - m - 1) + 1) (by omega) j' (by omega) _ hext q3 hq3
        (by simpa using hq3last.symm)
      have hl1 := (fwdPaths_props G hext).2.2.2.1
      have hl2 := (fwdPaths_props G hq3).2.2.2.1
      have := congrArg List.length heq
      omega
    · intro v hv hvf
      simp only [List.mem_singleton] at hv; subst hv
      have h1 := (fwdSet_subtree_iff G hchk_w (mem_singleton_self p_w) (q₀ := q') (i := m)
        (T := T_k - i) hq' (by omega) le_rfl).1 (by rw [← hpydef, hq'last]; exact hvf)
      obtain ⟨j, hjT, q2, hq2, hpref, hq2last⟩ := h1
      have heq := hchk_w.2.1 j (by omega) 0 (by omega) q2 hq2 [p_w, r_w] (fwdPaths_zero_mem G hadj_pw) hq2last
      have hlen2 := hpref.length_le
      have hlenq' := (fwdPaths_props G hq').2.2.2.1
      rw [heq] at hlen2; simp [hlenq'] at hlen2; omega
  · have h1 := (hchar γ hγ).1
    have : ((γ.length - 1 : ℕ) : ℝ) ≤ (T_k - i : ℕ) := by exact_mod_cast (le_of_lt h1)
    have h3R : ((T_k - i : ℕ) : ℝ) ≤ 3 * (R : ℝ) := by exact_mod_cast (show T_k - i ≤ 3 * R by omega)
    linarith

/-- Helper: `bInt` satisfies `BatchTreeSpec` with spine `sp = u.reverse` and `M = 10 * K / c0 + 3`. -/
lemma bInt_spec {d : ℕ} {lamLo Cb c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 2 ≤ R)
    {lam : V → ℝ} {O : Finset V} {W : V → ℝ} {a₀ x : V}
    (hRow : RowOK G d lamLo Cb lam O W a₀ x)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {k : ℕ} (hk : k < nBat R θ)
    {u : List V} (hu : u ∈ rtPre G a₀ x (batAt R θ k).start)
    (hlive : liveAt G d c0 W O R θ a₀ x u k) :
    BatchTreeSpec G d lamLo lam O R (10 * (K : ℝ) / c0 + 3)
      (bInt G R θ a₀ x u k) (vtx x u (batAt R θ k).start) u.reverse := by
  have hc := batches_contig hc0 (by omega) hθ
  have hst_mono : ∀ {a b : ℕ}, a < nBat R θ → b < nBat R θ → a ≤ b →
      (batAt R θ a).start ≤ (batAt R θ b).start := fun ha hb hab => by
    rw [batAt_eq_getElem R θ ha, batAt_eq_getElem R θ hb]; exact hc.mono_start ha hb hab
  have hst_step : ∀ {a : ℕ}, a + 1 < nBat R θ →
      (batAt R θ a).start + (batAt R θ a).len = (batAt R θ (a + 1)).start := fun {a} ha => by
    rw [batAt_eq_getElem R θ (by omega), batAt_eq_getElem R θ ha]; exact hc.step a ha
  have hu_len : u.length = (batAt R θ k).start + 1 := (rtPre_props G hu).2.2.2.1
  -- Shorthands for pieces `F k'`, `D k'`, `P k' = F k' \ D k'`.
  let F : ℕ → Finset V := fun k' =>
    fwdSet G (prd a₀ u (batAt R θ k').start) (vtx x u (batAt R θ k').start) (batAt R θ k').dep
  let Dset : ℕ → Finset V := fun k' =>
    fwdSet G (prd a₀ u ((batAt R θ k').start + (batAt R θ k').len))
      (vtx x u ((batAt R θ k').start + (batAt R θ k').len))
      ((batAt R θ k').dep - (batAt R θ k').len)
  let P : ℕ → Finset V := fun k' => F k' \ Dset k'
  have hret_eq : ∀ m, retInt G R θ a₀ x u m = (range m).biUnion P := fun _ => rfl
  have hbInt_eq : ∀ m, bInt G R θ a₀ x u m = retInt G R θ a₀ x u m ∪ F m := fun _ => rfl
  have hpk_inc : ∀ k' ≤ k, prd a₀ u (batAt R θ k').start ∈ insert a₀ (retInt G R θ a₀ x u k') :=
    fun k' hk' => by
      have hk'n : k' < nBat R θ := by omega
      have hst_le : (batAt R θ k').start ≤ (batAt R θ k).start := hst_mono hk'n hk hk'
      have h := prd_mem_inc_gen G hc0 (by omega) hθ hRow.dart (k' := k') (le_of_lt hk'n) hu
        (by simp [Nat.ne_of_lt hk'n, hst_le])
      simpa [Nat.ne_of_lt hk'n] using h
  have hfwd : ∀ k' ≤ k, chkFwd G d O (insert a₀ (retInt G R θ a₀ x u k'))
      (prd a₀ u (batAt R θ k').start) (vtx x u (batAt R θ k').start) (3 * R) :=
    fun k' hk' => (hlive k' hk').2.2
  have hbp : ∀ k' ≤ k, SCCutsPre.bPlus G d O (prd a₀ u (batAt R θ k').start)
      (vtx x u (batAt R θ k').start) (jHor d R) ≤ ((d : ℝ)⁻¹) ^ (1000 * R) :=
    fun k' hk' => chkAt_bPlus_le G hc0 (by omega) hθ (by omega) hu
      (hst_mono (by omega) hk hk') (hlive k' hk')
  have hadj_k : ∀ k' ≤ k, G.Adj (prd a₀ u (batAt R θ k').start) (vtx x u (batAt R θ k').start) :=
    fun k' hk' => rtPre_adj_prd_vtx G hRow.dart hu (hst_mono (by omega) hk hk')
  have hbnd : ∀ k' ≤ k, 1 ≤ (batAt R θ k').len ∧ (batAt R θ k').len ≤ R ∧
      2 * R ≤ (batAt R θ k').dep ∧ (batAt R θ k').dep ≤ 3 * R :=
    fun k' hk' => batAt_bounds hc0 (by omega) hθ (by omega)
  -- For `k' < k`, `routeSeg` of batch `k'` lies in `F k'` and characterizes `Dset k'`.
  have hseg_next : ∀ k' < k,
      let qn := routeSeg a₀ u (batAt R θ k').start (batAt R θ k').len
      qn ∈ SCLarge.fwdPaths G (prd a₀ u (batAt R θ k').start) (vtx x u (batAt R θ k').start)
        (batAt R θ k').len ∧
      qn.getLastD (prd a₀ u (batAt R θ k').start) = vtx x u (batAt R θ (k' + 1)).start ∧
      qn.getD (batAt R θ k').len (prd a₀ u (batAt R θ k').start) =
        prd a₀ u (batAt R θ (k' + 1)).start := by
    intro k' hk'
    have hstep := hst_step (by omega : k' + 1 < nBat R θ)
    have hle : (batAt R θ k').start + (batAt R θ k').len ≤ (batAt R θ k).start := by
      rw [hstep]; exact hst_mono (by omega) hk (by omega)
    refine ⟨routeSeg_mem_fwdPaths G hRow.dart hu hle, ?_, ?_⟩
    · rw [routeSeg_getLastD (x := x) hu_len hle, hstep]
    · rw [routeSeg_prev (x := x) hu_len hle, hstep]
  have hDset_iff : ∀ k' < k, ∀ y,
      y ∈ Dset k' ↔ ∃ j < (batAt R θ k').dep,
        ∃ q ∈ SCLarge.fwdPaths G (prd a₀ u (batAt R θ k').start) (vtx x u (batAt R θ k').start) j,
          routeSeg a₀ u (batAt R θ k').start (batAt R θ k').len <+: q ∧
          q.getLastD (prd a₀ u (batAt R θ k').start) = y := by
    intro k' hk' y
    have hstep := hst_step (by omega : k' + 1 < nBat R θ)
    obtain ⟨hqn, hqn_last, hqn_prev⟩ := hseg_next k' hk'
    have hb := hbnd k' (le_of_lt hk')
    have h := fwdSet_subtree_iff G (y := y) (hfwd k' (le_of_lt hk')) (hpk_inc k' (le_of_lt hk'))
      hqn (by omega) hb.2.2.2
    rw [hqn_prev, hqn_last, ← hstep] at h
    exact h
  -- `retInt` monotonicity
  have hret_sub : ∀ {a b}, a ≤ b → retInt G R θ a₀ x u a ⊆ retInt G R θ a₀ x u b := by
    intro a b hab y hy
    rw [hret_eq] at hy ⊢; rw [mem_biUnion] at hy ⊢
    obtain ⟨j, hj, hyj⟩ := hy
    exact ⟨j, mem_range.2 (lt_of_lt_of_le (mem_range.1 hj) hab), hyj⟩
  -- Key property: `Disjoint (retInt k') (F k')` and unique bridge `p_{k'} — v_{k'}` for `k' ≤ k`.
  have hdisj_F : ∀ k' ≤ k, Disjoint (retInt G R θ a₀ x u k') (F k') := by
    intro k' hk'
    rw [Finset.disjoint_left]
    intro y hy_ret hy_F
    unfold F fwdSet at hy_F; rw [mem_biUnion] at hy_F
    obtain ⟨j, hj, hyj⟩ := hy_F; rw [mem_range] at hj; rw [mem_image] at hyj
    obtain ⟨q, hq, rfl⟩ := hyj
    have hb := hbnd k' hk'
    by_cases hj0 : j = 0
    · subst hj0
      have hq0 := fwdPaths_zero_eq G hq; subst hq0
      change vtx x u (batAt R θ k').start ∈ retInt G R θ a₀ x u k' at hy_ret
      rw [hret_eq, mem_biUnion] at hy_ret
      obtain ⟨j', hj', hyP⟩ := hy_ret; rw [mem_range] at hj'
      cases k' with
      | zero => omega
      | succ k1 =>
        obtain ⟨hqn, hqn_last, _⟩ := hseg_next k1 (by omega)
        have hb1 := hbnd k1 (by omega)
        by_cases hj1 : j' = k1
        · rcases hj1.symm with rfl
          have hmemD : vtx x u (batAt R θ (k1 + 1)).start ∈ Dset k1 :=
            (hDset_iff k1 (by omega) _).2 ⟨(batAt R θ k1).len, by omega, _, hqn, List.prefix_refl _, hqn_last⟩
          exact (mem_sdiff.1 hyP).2 hmemD
        · have hmem_inc : vtx x u (batAt R θ (k1 + 1)).start ∈ insert a₀ (retInt G R θ a₀ x u k1) :=
            mem_insert_of_mem (by rw [hret_eq, mem_biUnion]; exact ⟨j', mem_range.2 (by omega), hyP⟩)
          have hnot_inc := (hfwd k1 (by omega)).2.2 (batAt R θ k1).len hb1.1 (by omega) _ hqn
          exact hnot_inc.2.1 (hqn_last.symm ▸ hmem_inc)
    · exact ((hfwd k' hk').2.2 j (by omega) (by omega) q hq).2.1 (mem_insert_of_mem hy_ret)
  have hbridge_F : ∀ k' ≤ k, 1 ≤ k' → ∀ a ∈ retInt G R θ a₀ x u k', ∀ b ∈ F k',
      G.Adj a b → a = prd a₀ u (batAt R θ k').start ∧ b = vtx x u (batAt R θ k').start := by
    intro k' hk' hk'1 a ha b hb hadj_ab
    have hb_b := hbnd k' hk'
    unfold F fwdSet at hb; rw [mem_biUnion] at hb
    obtain ⟨j, hj, hbj⟩ := hb; rw [mem_range] at hj; rw [mem_image] at hbj
    obtain ⟨q, hq, rfl⟩ := hbj
    have hj0 : j = 0 := by
      by_contra hne
      exact ((hfwd k' hk').2.2 j (by omega) (by omega) q hq).2.2 a (mem_insert_of_mem ha) hadj_ab.symm
    subst hj0
    have hq0 := fwdPaths_zero_eq G hq; subst hq0
    change G.Adj a (vtx x u (batAt R θ k').start) at hadj_ab
    refine ⟨?_, rfl⟩
    cases k' with
    | zero => omega
    | succ k1 =>
      obtain ⟨hqn, hqn_last, hqn_prev⟩ := hseg_next k1 (by omega)
      have hb1 := hbnd k1 (by omega)
      rw [hret_eq, mem_biUnion] at ha
      obtain ⟨j', hj', haP⟩ := ha; rw [mem_range] at hj'
      have hj1 : j' = k1 := by
        by_contra hne
        have ha_inc : a ∈ insert a₀ (retInt G R θ a₀ x u k1) :=
          mem_insert_of_mem (by rw [hret_eq, mem_biUnion]; exact ⟨j', mem_range.2 (by omega), haP⟩)
        exact ((hfwd k1 (by omega)).2.2 (batAt R θ k1).len hb1.1 (by omega) _ hqn).2.2 a ha_inc
          (hqn_last.symm ▸ hadj_ab.symm)
      rcases hj1.symm with rfl
      obtain ⟨haF, ha_notD⟩ := mem_sdiff.1 haP
      unfold F fwdSet at haF; rw [mem_biUnion] at haF
      obtain ⟨r', hr', har'⟩ := haF; rw [mem_range] at hr'; rw [mem_image] at har'
      obtain ⟨q', hq', hq'last⟩ := har'
      have hadj_q : G.Adj ((routeSeg a₀ u (batAt R θ k1).start (batAt R θ k1).len).getLastD
          (prd a₀ u (batAt R θ k1).start)) (q'.getLastD (prd a₀ u (batAt R θ k1).start)) := by
        rw [hqn_last, hq'last]; exact hadj_ab.symm
      rcases fwdPath_no_extra_edge G (hfwd k1 (by omega)) (hpk_inc k1 (by omega)) hqn (by omega)
          hq' (by omega) hadj_q with ⟨_, hq'eq⟩ | hq'eq
      · obtain ⟨_, hdl_last⟩ := fwdPath_dropLast G (r := (batAt R θ k1).len - 1) (by
          rwa [Nat.sub_add_cancel hb1.1])
        rw [← hq'last, hq'eq, hdl_last, Nat.sub_add_cancel hb1.1, hqn_prev]
      · exfalso
        apply ha_notD
        rw [hDset_iff k1 (by omega)]
        exact ⟨r', hr', q', hq', hq'eq ▸ List.prefix_append _ _, hq'last⟩
  -- `TreeReg` on `P k'` rooted at `v_{k'}` (for `k' < k`)
  have hP_tree : ∀ k' < k, TreeReg G d lamLo lam (P k') (vtx x u (batAt R θ k').start) := by
    intro k' hk'
    have hb := hbnd k' (le_of_lt hk')
    obtain ⟨hTF, hcharF⟩ := fwdSet_tree_reg G (hfwd k' (le_of_lt hk')) (hpk_inc k' (le_of_lt hk'))
      (hadj_k k' (le_of_lt hk')) (by omega) hb.2.2.2 hRow.lam_ok
    have hv_in_P : vtx x u (batAt R θ k').start ∈ P k' := by
      refine mem_sdiff.2 ⟨hTF.root_mem, fun hD => ?_⟩
      obtain ⟨j, _, q, hq, hpref, hqlast⟩ := (hDset_iff k' hk' _).1 hD
      have heq := (hfwd k' (le_of_lt hk')).2.1 j (by omega) 0 (by omega) q hq
        [prd a₀ u (batAt R θ k').start, vtx x u (batAt R θ k').start]
        (fwdPaths_zero_mem G (hadj_k k' (le_of_lt hk'))) hqlast
      have h1 := hpref.length_le
      have h2 := (fwdPaths_props G (hseg_next k' hk').1).2.2.2.1
      rw [heq] at h1; simp at h1; omega
    refine
      { root_mem := hv_in_P
        lam_ok := fun y hy => hRow.lam_ok y
        conn := fun y hy => ?_
        uniq := fun γ₁ hγ₁ γ₂ hγ₂ hlast =>
          hTF.uniq γ₁ ((mem_ipath G).2 ⟨((mem_ipath G).1 hγ₁).1, fun w hw => (mem_sdiff.1 (((mem_ipath G).1 hγ₁).2 w hw)).1⟩)
            γ₂ ((mem_ipath G).2 ⟨((mem_ipath G).1 hγ₂).1, fun w hw => (mem_sdiff.1 (((mem_ipath G).1 hγ₂).2 w hw)).1⟩) hlast }
    obtain ⟨hyF, hy_notD⟩ := mem_sdiff.1 hy
    obtain ⟨γ, hγ, hylast⟩ := hTF.conn y hyF
    refine ⟨γ, (mem_ipath G).2 ⟨((mem_ipath G).1 hγ).1, fun w hw => ?_⟩, hylast⟩
    refine mem_sdiff.2 ⟨((mem_ipath G).1 hγ).2 w hw, fun hwD => hy_notD ?_⟩
    -- If `w ∈ γ` were in `Dset k'`, then `y` (descendant of `w` in `F k'`) would also be in `Dset k'`.
    obtain ⟨hγlen, hqγ⟩ := hcharF γ hγ
    obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hw
    have htake : (prd a₀ u (batAt R θ k').start :: γ).take (idx + 2) ∈
        SCLarge.fwdPaths G (prd a₀ u (batAt R θ k').start) (vtx x u (batAt R θ k').start) idx :=
      fwdPath_take G hqγ (by omega)
    have htake_last : ((prd a₀ u (batAt R θ k').start :: γ).take (idx + 2)).getLastD
        (prd a₀ u (batAt R θ k').start) = γ[idx] := by
      have htl : ((prd a₀ u (batAt R θ k').start :: γ).take (idx + 2)).length = idx + 2 := by
        simp only [List.length_take, List.length_cons]; omega
      rw [getLastD_eq_getElem_of_len _ htl, List.getElem_take]; rfl
    obtain ⟨j, hj, q2, hq2, hpref2, hq2last⟩ := (hDset_iff k' hk' _).1 hwD
    have heq := (hfwd k' (le_of_lt hk')).2.1 idx (by omega) j (by omega) _ htake q2 hq2
      (htake_last.trans hq2last.symm)
    rw [← heq] at hpref2
    refine (hDset_iff k' hk' y).2 ⟨γ.length - 1, hγlen, _, hqγ,
      hpref2.trans (List.take_prefix _ _), ?_⟩
    have hne := ne_nil_of_mem_ipath G hγ
    rw [List.getLastD_eq_getLast?, List.getLast?_cons_of_ne_nil hne, ← List.getLastD_eq_getLast?,
      getLastD_congr_dflt hne _ (vtx x u (batAt R θ k').start)]
    exact hylast
  -- Inductively prove `TreeReg` on `retInt k'` (for `1 ≤ k' ≤ k`) and on `bInt k`.
  have hret_tree : ∀ k' ≤ k, 1 ≤ k' →
      TreeReg G d lamLo lam (retInt G R θ a₀ x u k') (prd a₀ u (batAt R θ k').start) := by
    intro k'
    induction k' with
    | zero => intro _ h; omega
    | succ k1 ih =>
      intro hk1 _
      have hret_step : retInt G R θ a₀ x u (k1 + 1) = retInt G R θ a₀ x u k1 ∪ P k1 := by
        rw [hret_eq, hret_eq, Finset.range_add_one, biUnion_insert, union_comm]
      have hp_in_P : prd a₀ u (batAt R θ (k1 + 1)).start ∈ P k1 := by
        have hstep := hst_step (by omega : k1 + 1 < nBat R θ)
        have hst_le : (batAt R θ (k1 + 1)).start ≤ (batAt R θ k).start := hst_mono (by omega) hk hk1
        have h := hpk_inc (k1 + 1) hk1
        rcases mem_insert.1 h with ha0 | hret
        · exfalso
          have hp_in_u : prd a₀ u (batAt R θ (k1 + 1)).start ∈ u := by
            have hb1 := hbnd k1 (by omega)
            rw [prd_eq_getElem (by omega) (by omega)]
            exact List.getElem_mem (by omega)
          exact (rtPre_props G hu).2.2.2.2 (ha0 ▸ hp_in_u)
        · rw [hret_step, mem_union] at hret
          rcases hret with hold | hnew
          · exfalso
            obtain ⟨hqn, _, hqn_prev⟩ := hseg_next k1 (by omega)
            have hb1 := hbnd k1 (by omega)
            obtain ⟨hdl, hdl_last⟩ := fwdPath_dropLast G (r := (batAt R θ k1).len - 1) (by
              rwa [Nat.sub_add_cancel hb1.1])
            have hmemF : prd a₀ u (batAt R θ (k1 + 1)).start ∈ F k1 := by
              unfold F fwdSet; rw [mem_biUnion]
              exact ⟨(batAt R θ k1).len - 1, mem_range.2 (by omega),
                mem_image.2 ⟨_, hdl, hdl_last.trans (by rw [Nat.sub_add_cancel hb1.1]; exact hqn_prev)⟩⟩
            exact Finset.disjoint_left.1 (hdisj_F k1 (by omega)) hold hmemF
          · exact hnew
      rw [hret_step]
      cases k1 with
      | zero =>
        have hret0 : retInt G R θ a₀ x u 0 = ∅ := by simp [retInt]
        rw [hret0, empty_union]
        exact treeReg_reroot G (hP_tree 0 (by omega)) hp_in_P
      | succ k0 =>
        have hT1 := ih (by omega) (Nat.succ_pos k0)
        have hT2 := hP_tree (k0 + 1) (by omega)
        have hdisj : Disjoint (retInt G R θ a₀ x u (k0 + 1)) (P (k0 + 1)) :=
          (hdisj_F (k0 + 1) (by omega)).mono_right sdiff_subset
        have hbr : ∀ a ∈ retInt G R θ a₀ x u (k0 + 1), ∀ b ∈ P (k0 + 1), G.Adj a b →
            a = prd a₀ u (batAt R θ (k0 + 1)).start ∧ b = vtx x u (batAt R θ (k0 + 1)).start :=
          fun a ha b hb hadj => hbridge_F (k0 + 1) (by omega) (Nat.succ_pos k0) a ha b (mem_sdiff.1 hb).1 hadj
        have hTu := treeReg_union_bridge G hdisj hT1 hT2 (hadj_k (k0 + 1) (by omega)) hbr
        exact treeReg_reroot G hTu (mem_union_right _ hp_in_P)
  have hbInt_tree : TreeReg G d lamLo lam (bInt G R θ a₀ x u k) (vtx x u (batAt R θ k).start) := by
    have hbk := hbnd k le_rfl
    obtain ⟨hTFk, _⟩ := fwdSet_tree_reg G (hfwd k le_rfl) (hpk_inc k le_rfl) (hadj_k k le_rfl)
      (by omega) hbk.2.2.2 hRow.lam_ok
    rw [hbInt_eq]
    cases k with
    | zero =>
      have h0 : retInt G R θ a₀ x u 0 = ∅ := by simp [retInt]
      rw [h0, empty_union]; exact hTFk
    | succ k1 =>
      exact treeReg_union_bridge G (hdisj_F (k1 + 1) le_rfl) (hret_tree (k1 + 1) le_rfl (Nat.succ_pos k1))
        hTFk (hadj_k (k1 + 1) le_rfl) (hbridge_F (k1 + 1) le_rfl (Nat.succ_pos k1))
  -- Spine membership: every `u[t]` (`t ≤ st_k`) lies in `bInt k`.
  have hu_in_bInt : ∀ (t : ℕ) (ht : t ≤ (batAt R θ k).start),
      u[t]'(by omega) ∈ bInt G R θ a₀ x u k := by
    intro t ht
    rcases ht.eq_or_lt with rfl | htlt
    · rw [← vtx_eq_getElem (by omega)]; exact hbInt_tree.root_mem
    · obtain ⟨k', hk'k, hk'1, hk'2⟩ := exists_bat_of_lt hc0 (by omega) hθ hk htlt
      have hb' := hbnd k' (le_of_lt hk'k)
      rw [hbInt_eq]; apply mem_union_left
      rw [hret_eq, mem_biUnion]
      refine ⟨k', mem_range.2 hk'k, mem_sdiff.2 ⟨?_, ?_⟩⟩
      · unfold F fwdSet; rw [mem_biUnion]
        refine ⟨t - (batAt R θ k').start, mem_range.2 (by omega), mem_image.2
          ⟨routeSeg a₀ u (batAt R θ k').start (t - (batAt R θ k').start),
            routeSeg_mem_fwdPaths G hRow.dart hu (by omega), ?_⟩⟩
        rw [routeSeg_getLastD (x := x) hu_len (by omega), Nat.add_sub_of_le hk'1, vtx_eq_getElem (by omega)]
      · intro hD
        obtain ⟨j, hj, q, hq, hpref, hqlast⟩ := (hDset_iff k' hk'k _).1 hD
        have hseg := routeSeg_mem_fwdPaths G hRow.dart hu (t₀ := (batAt R θ k').start)
          (j := t - (batAt R θ k').start) (by omega)
        have hseg_last : (routeSeg a₀ u (batAt R θ k').start (t - (batAt R θ k').start)).getLastD
            (prd a₀ u (batAt R θ k').start) = u[t]'(by omega) := by
          rw [routeSeg_getLastD (x := x) hu_len (by omega), Nat.add_sub_of_le hk'1, vtx_eq_getElem (by omega)]
        have heq := (hfwd k' (le_of_lt hk'k)).2.1 j (by omega) (t - (batAt R θ k').start) (by omega)
          q hq _ hseg (hqlast.trans hseg_last.symm)
        have h1 := hpref.length_le
        have h2 := (fwdPaths_props G (hseg_next k' hk'k).1).2.2.2.1
        have h3 := (fwdPaths_props G hseg).2.2.2.1
        rw [heq, h3, h2] at h1; omega
  have hsp_ipath : u.reverse ∈ ipath G (bInt G R θ a₀ x u k) (vtx x u (batAt R θ k).start) := by
    have hu_ip : u ∈ ipath G (bInt G R θ a₀ x u k) x := by
      obtain ⟨hh, hnd, hch, _, _⟩ := rtPre_props G hu
      refine (mem_ipath G).2 ⟨⟨hh, hnd, hch⟩, fun y hy => ?_⟩
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 hy
      exact hu_in_bInt t (by omega)
    have hrev := reverse_mem_ipath G hu_ip
    have hlast : u.getLastD x = vtx x u (batAt R θ k).start := by
      rw [getLastD_eq_getElem_of_len x hu_len, vtx_eq_getElem (by omega)]
    rwa [hlast] at hrev
  -- Crucial helper: given `k' ≤ k`, `1 ≤ d_y < T_{k'}`, `q_y ∈ fwdPaths k' d_y`, `y = q_y.getLastD`
  -- with `y ∉ u` (and if `k' < k`, `¬ (q_next <+: q_y)`), build `RegAnchor` at `(p_y, y, T_{k'} - d_y)` disjoint from `u`!
  have mk_anchor : ∀ k' ≤ k, ∀ d_y, 1 ≤ d_y → d_y < (batAt R θ k').dep →
      ∀ q_y ∈ SCLarge.fwdPaths G (prd a₀ u (batAt R θ k').start) (vtx x u (batAt R θ k').start) d_y,
      let y := q_y.getLastD (prd a₀ u (batAt R θ k').start)
      let p_y := q_y.getD d_y (prd a₀ u (batAt R θ k').start)
      y ∉ u → (∀ hk' : k' < k, ¬ (routeSeg a₀ u (batAt R θ k').start (batAt R θ k').len <+: q_y)) →
      RegAnchor G d O R (bInt G R θ a₀ x u k) y p_y ((batAt R θ k').dep - d_y) ∧
      ∀ w ∈ u.reverse, w ∉ fwdSet G p_y y ((batAt R θ k').dep - d_y) := by
    intro k' hk' d_y hd_pos hd_lt q_y hq_y y p_y hy_not_u hnot_pref
    have hb' := hbnd k' hk'
    have hadj_py : G.Adj p_y y := (fwdPaths_props G hq_y).2.2.2.2.2
    -- Every `w ∈ fwdSet G p_y y (T_{k'} - d_y)` lies in `P k'` (if `k' < k`) or `F k` (if `k' = k`), and `w ∉ u`.
    have hfwd_sub_piece : ∀ w ∈ fwdSet G p_y y ((batAt R θ k').dep - d_y),
        (if k' < k then w ∈ P k' else w ∈ F k') ∧ w ∉ u := by
      intro w hw
      have hsub_if := (fwdSet_subtree_iff G (hfwd k' hk') (hpk_inc k' hk') hq_y hd_lt hb'.2.2.2).1 hw
      obtain ⟨j, hjT, q_w, hq_w, hpref_yw, hqw_last⟩ := hsub_if
      have hj_ge : d_y ≤ j := by
        have h1 := hpref_yw.length_le
        have h2 := (fwdPaths_props G hq_y).2.2.2.1
        have h3 := (fwdPaths_props G hq_w).2.2.2.1
        omega
      have hw_F : w ∈ F k' := by
        unfold F fwdSet; rw [mem_biUnion]
        exact ⟨j, mem_range.2 hjT, mem_image.2 ⟨q_w, hq_w, hqw_last⟩⟩
      have hw_not_D : ∀ hk'lt : k' < k, w ∉ Dset k' := fun hk'lt hwD => by
        obtain ⟨j2, _, q2, hq2, hpref_n, hq2last⟩ := (hDset_iff k' hk'lt w).1 hwD
        have heq := (hfwd k' hk').2.1 j (by omega) j2 (by omega) q_w hq_w q2 hq2 (hqw_last.trans hq2last.symm)
        rw [← heq] at hpref_n
        have hl_y := (fwdPaths_props G hq_y).2.2.2.1
        have hl_n := (fwdPaths_props G (hseg_next k' hk'lt).1).2.2.2.1
        rcases le_or_gt (batAt R θ k').len d_y with hle | hgt
        · exact hnot_pref hk'lt (List.prefix_of_prefix_length_le hpref_n hpref_yw (by omega))
        · have hyn : q_y <+: routeSeg a₀ u (batAt R θ k').start (batAt R θ k').len :=
            List.prefix_of_prefix_length_le hpref_yw hpref_n (by omega)
          have hstep := hst_step (by omega : k' + 1 < nBat R θ)
          have hle_st : (batAt R θ k').start + (batAt R θ k').len ≤ (batAt R θ k).start := by
            rw [hstep]; exact hst_mono (by omega) hk (by omega)
          have hy_eq : y = u[(batAt R θ k').start + d_y]'(by omega) := by
            have hidx_lt : d_y + 1 < q_y.length := by omega
            have h1 : y = q_y[d_y + 1]'hidx_lt := getLastD_eq_getElem_of_len _ hl_y
            have h2 : q_y[d_y + 1]'hidx_lt = (routeSeg a₀ u (batAt R θ k').start (batAt R θ k').len)[d_y + 1]'(by omega) := by
              obtain ⟨rest, hrest⟩ := hyn
              simp only [← hrest, List.getElem_append_left hidx_lt]
            rw [h1, h2, routeSeg_getElem (x := x) hu_len hle_st (by omega)]
            simp only [Nat.succ_ne_zero, ↓reduceIte]
            exact vtx_eq_getElem (by omega)
          exact hy_not_u (hy_eq ▸ List.getElem_mem (by omega))
      have hw_piece : if k' < k then w ∈ P k' else w ∈ F k' := by
        split_ifs with hlt
        · exact mem_sdiff.2 ⟨hw_F, hw_not_D hlt⟩
        · exact hw_F
      have hw_not_u : w ∉ u := by
        intro hwu
        obtain ⟨t, ht, hwt⟩ := List.mem_iff_getElem.1 hwu
        have ht_le : t ≤ (batAt R θ k).start := by omega
        by_cases ht1 : t < (batAt R θ k').start
        · -- `u[t] ∈ retInt k'`, contradicting `chkFwd` at `k'` (since `j ≥ d_y ≥ 1`).
          obtain ⟨j', hj'k', hj'1, hj'2⟩ := exists_bat_of_lt hc0 (by omega) hθ (by omega) ht1
          have hbj' := hbnd j' (by omega)
          have hu_in_ret : u[t]'ht ∈ retInt G R θ a₀ x u k' := by
            rw [hret_eq, mem_biUnion]
            refine ⟨j', mem_range.2 hj'k', mem_sdiff.2 ⟨?_, fun hD => ?_⟩⟩
            · unfold F fwdSet; rw [mem_biUnion]
              refine ⟨t - (batAt R θ j').start, mem_range.2 (by omega), mem_image.2
                ⟨routeSeg a₀ u (batAt R θ j').start (t - (batAt R θ j').start),
                  routeSeg_mem_fwdPaths G hRow.dart hu (by omega), ?_⟩⟩
              rw [routeSeg_getLastD (x := x) hu_len (by omega), Nat.add_sub_of_le hj'1, vtx_eq_getElem (by omega)]
            · obtain ⟨j2, _, q2, hq2, hpref2, hq2last⟩ := (hDset_iff j' (by omega) _).1 hD
              have hseg := routeSeg_mem_fwdPaths G hRow.dart hu (t₀ := (batAt R θ j').start)
                (j := t - (batAt R θ j').start) (by omega)
              have hseg_last : (routeSeg a₀ u (batAt R θ j').start (t - (batAt R θ j').start)).getLastD
                  (prd a₀ u (batAt R θ j').start) = u[t]'ht := by
                rw [routeSeg_getLastD (x := x) hu_len (by omega), Nat.add_sub_of_le hj'1, vtx_eq_getElem (by omega)]
              have heq := (hfwd j' (by omega)).2.1 j2 (by omega) (t - (batAt R θ j').start) (by omega)
                q2 hq2 _ hseg (hq2last.trans hseg_last.symm)
              have h1 := hpref2.length_le
              have h2 := (fwdPaths_props G (hseg_next j' (by omega)).1).2.2.2.1
              have h3 := (fwdPaths_props G hseg).2.2.2.1
              rw [heq, h3, h2] at h1; omega
          exact ((hfwd k' hk').2.2 j (by omega) (by omega) q_w hq_w).2.1
            (mem_insert_of_mem (by rwa [hqw_last, ← hwt]))
        · by_cases hk'eq : k' = k
          · subst hk'eq
            have ht_eq : t = (batAt R θ k').start := by omega
            subst ht_eq
            have hq0 := fwdPaths_zero_mem G (hadj_k k' le_rfl)
            have heq := (hfwd k' le_rfl).2.1 j (by omega) 0 (by omega) q_w hq_w _ hq0
              (hqw_last.trans (hwt.symm.trans (vtx_eq_getElem (by omega)).symm))
            have h1 := (fwdPaths_props G hq_w).2.2.2.1
            rw [heq] at h1; simp at h1; omega
          · have hk'lt : k' < k := by omega
            have hstep := hst_step (by omega : k' + 1 < nBat R θ)
            by_cases ht2 : t < (batAt R θ (k' + 1)).start
            · have hseg := routeSeg_mem_fwdPaths G hRow.dart hu (t₀ := (batAt R θ k').start)
                (j := t - (batAt R θ k').start) (by omega)
              have hseg_last : (routeSeg a₀ u (batAt R θ k').start (t - (batAt R θ k').start)).getLastD
                  (prd a₀ u (batAt R θ k').start) = u[t]'ht := by
                rw [routeSeg_getLastD (x := x) hu_len (by omega), Nat.add_sub_of_le (by omega), vtx_eq_getElem (by omega)]
              have heq := (hfwd k' hk').2.1 j (by omega) (t - (batAt R θ k').start) (by omega)
                q_w hq_w _ hseg (hqw_last.trans (hwt.symm.trans hseg_last.symm))
              rw [heq] at hpref_yw
              have hl_y := (fwdPaths_props G hq_y).2.2.2.1
              have h1 := hpref_yw.length_le
              have h2 := (fwdPaths_props G hseg).2.2.2.1
              have hy_eq : y = u[(batAt R θ k').start + d_y]'(by omega) := by
                have hidx : d_y + 1 < q_y.length := by omega
                have ha : y = q_y[d_y + 1]'hidx := getLastD_eq_getElem_of_len _ hl_y
                have hb : q_y[d_y + 1]'hidx = (routeSeg a₀ u (batAt R θ k').start (t - (batAt R θ k').start))[d_y + 1]'(by omega) := by
                  obtain ⟨rest, hrest⟩ := hpref_yw
                  simp only [← hrest, List.getElem_append_left hidx]
                rw [ha, hb, routeSeg_getElem (x := x) hu_len (by omega) (by omega)]
                simp only [Nat.succ_ne_zero, ↓reduceIte]
                exact vtx_eq_getElem (by omega)
              exact hy_not_u (hy_eq ▸ List.getElem_mem (by omega))
            · -- `t ≥ st_{k'+1}`: `u[t]` lies in `F k''` for some `k' < k'' ≤ k`, disjoint from `retInt k'' ⊇ P k'`.
              have hwP : w ∈ P k' := by simpa [hk'lt] using hw_piece
              have hbk := hbnd k le_rfl
              rcases ht_le.eq_or_lt with rfl | ht_lt_k
              · have h1 : u[(batAt R θ k).start]'ht ∈ F k := by
                  rw [← vtx_eq_getElem (by omega)]
                  unfold F fwdSet; rw [mem_biUnion]
                  exact ⟨0, mem_range.2 (by omega), mem_image.2 ⟨_, fwdPaths_zero_mem G (hadj_k k le_rfl), rfl⟩⟩
                have h2 : u[(batAt R θ k).start]'ht ∈ retInt G R θ a₀ x u k := by
                  rw [hret_eq, mem_biUnion]; exact ⟨k', mem_range.2 hk'lt, hwt ▸ hwP⟩
                exact Finset.disjoint_left.1 (hdisj_F k le_rfl) h2 h1
              · obtain ⟨k'', hk''k, hk''1, hk''2⟩ := exists_bat_of_lt hc0 (by omega) hθ hk ht_lt_k
                have hk'lt'' : k' < k'' := by
                  by_contra hle
                  have h1 : (batAt R θ k'').start + (batAt R θ k'').len ≤ (batAt R θ (k' + 1)).start := by
                    by_cases heq : k'' = k'
                    · subst heq; exact le_of_eq hstep
                    · rw [hst_step (by omega : k'' + 1 < nBat R θ)]
                      exact hst_mono (by omega) (by omega) (by omega)
                  omega
                have h1 : u[t]'ht ∈ F k'' := by
                  have hb'' := hbnd k'' (le_of_lt hk''k)
                  unfold F fwdSet; rw [mem_biUnion]
                  refine ⟨t - (batAt R θ k'').start, mem_range.2 (by omega), mem_image.2
                    ⟨routeSeg a₀ u (batAt R θ k'').start (t - (batAt R θ k'').start),
                      routeSeg_mem_fwdPaths G hRow.dart hu (by omega), ?_⟩⟩
                  rw [routeSeg_getLastD (x := x) hu_len (by omega), Nat.add_sub_of_le hk''1, vtx_eq_getElem (by omega)]
                have h2 : u[t]'ht ∈ retInt G R θ a₀ x u k'' := by
                  rw [hret_eq, mem_biUnion]; exact ⟨k', mem_range.2 hk'lt'', hwt ▸ hwP⟩
                exact Finset.disjoint_left.1 (hdisj_F k'' (le_of_lt hk''k)) h2 h1
      exact ⟨hw_piece, hw_not_u⟩
    have hsub_bInt : fwdSet G p_y y ((batAt R θ k').dep - d_y) ⊆ bInt G R θ a₀ x u k := by
      intro w hw
      have hp := (hfwd_sub_piece w hw).1
      split_ifs at hp with hlt
      · rw [hbInt_eq]; apply mem_union_left; rw [hret_eq, mem_biUnion]
        exact ⟨k', mem_range.2 hlt, hp⟩
      · have heq : k' = k := by omega
        subst heq; rw [hbInt_eq]; exact mem_union_right _ hp
    have hpy_in_bInt : p_y ∈ bInt G R θ a₀ x u k := by
      cases hd1 : d_y with
      | zero => omega
      | succ d1 =>
        subst hd1
        obtain ⟨hdl, hdl_last⟩ := fwdPath_dropLast G hq_y
        have hpy_F : p_y ∈ F k' := by
          unfold F fwdSet; rw [mem_biUnion]
          exact ⟨d1, mem_range.2 (by omega), mem_image.2 ⟨q_y.dropLast, hdl, hdl_last⟩⟩
        by_cases hk'lt : k' < k
        · rw [hbInt_eq]; apply mem_union_left; rw [hret_eq, mem_biUnion]
          refine ⟨k', mem_range.2 hk'lt, mem_sdiff.2 ⟨hpy_F, fun hD => ?_⟩⟩
          obtain ⟨j, _, q2, hq2, hpref2, hq2last⟩ := (hDset_iff k' hk'lt p_y).1 hD
          have heq := (hfwd k' hk').2.1 d1 (by omega) j (by omega) q_y.dropLast hdl q2 hq2
            (hdl_last.trans hq2last.symm)
          rw [← heq] at hpref2
          exact hnot_pref hk'lt (hpref2.trans (List.dropLast_prefix q_y))
        · have heq : k' = k := by omega
          subst heq; rw [hbInt_eq]; exact mem_union_right _ hpy_F
    refine ⟨⟨by omega, by omega, hpy_in_bInt, hadj_py,
      prd a₀ u (batAt R θ k').start, vtx x u (batAt R θ k').start, (batAt R θ k').dep, d_y,
      insert a₀ (retInt G R θ a₀ x u k'), hadj_k k' hk', hd_pos, by omega, hb'.2.2.2,
      hpk_inc k' hk', hfwd k' hk', hbp k' hk', q_y, hq_y, rfl, rfl, hsub_bInt, ?_, ?_⟩, ?_⟩
    · -- interior neighbours stay in `bInt k`
      intro j hj q' hq' z hadj_z
      have hcat := fwdPaths_concat G (hfwd k' hk') (hpk_inc k' hk') hq_y (j := j) (by omega) hq'
      by_cases hz_prev : z = q'.getD j p_y
      · cases j with
        | zero =>
          rw [fwdPaths_zero_eq G hq'] at hz_prev; simpa using hz_prev ▸ hpy_in_bInt
        | succ j1 =>
          obtain ⟨hdl', hdl'_last⟩ := fwdPath_dropLast G hq'
          exact hsub_bInt (by
            unfold fwdSet; rw [mem_biUnion]
            exact ⟨j1, mem_range.2 (by omega), mem_image.2 ⟨q'.dropLast, hdl', hdl'_last.trans hz_prev.symm⟩⟩)
      · have hzkids : z ∈ kidsF G ((q_y.dropLast ++ q'.tail).getD (d_y + j) (prd a₀ u (batAt R θ k').start))
            ((q_y.dropLast ++ q'.tail).getLastD (prd a₀ u (batAt R θ k').start)) := by
          unfold kidsF; rw [hcat.2.2, hcat.2.1, mem_erase, SimpleGraph.mem_neighborFinset]
          exact ⟨hz_prev, hadj_z⟩
        have hext := fwdPath_extend G (hfwd k' hk') (hpk_inc k' hk') hcat.1 (by omega) hzkids
        have hlen_qy := (fwdPaths_props G hq_y).2.2.2.1
        have hsplit := fwdPaths_split G (i := d_y) (j := j + 1)
          (by simpa [Nat.add_assoc] using hext)
        have htake : ((q_y.dropLast ++ q'.tail) ++ [z]).take (d_y + 2) = q_y := by
          have h1 := (fwdPaths_props G hcat.1).2.2.2.1
          rw [List.take_append_of_le_length (by omega)]
          have hq'len := (fwdPaths_props G hq').2.2.2.1
          have hq'1 := (fwdPaths_props G hq').2.2.2.2.1
          have hq_ne : q_y ≠ [] := by intro h; rw [h] at hlen_qy; simp at hlen_qy
          cases q' with
          | nil => simp at hq'len
          | cons a t =>
            cases t with
            | nil => simp at hq'len
            | cons b t' =>
              have hb_eq : b = y := Option.some.inj hq'1
              rcases hb_eq.symm with rfl
              have hqy_eq : q_y.dropLast ++ [y] = q_y := by
                have : y = q_y.getLast hq_ne := by
                  dsimp only [y]
                  rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hq_ne]; rfl
                rw [this, List.dropLast_append_getLast hq_ne]
              simp only [List.tail_cons]
              have : q_y.dropLast ++ (y :: t') = q_y ++ t' := by rw [← hqy_eq]; simp
              rw [this, List.take_left' hlen_qy]
        dsimp only at hsplit
        rw [← List.append_assoc, htake] at hsplit
        exact hsub_bInt (by
          unfold fwdSet; rw [mem_biUnion]
          exact ⟨j + 1, mem_range.2 (by omega), mem_image.2 ⟨_, hsplit.1, by rw [hsplit.2]; simp⟩⟩)
    · -- shell-adjacent vertices at depth `T_{k'} - d_y - 1` have forward children outside `bInt k`
      intro q' hq' z hz hzin
      have hcat := fwdPaths_concat G (hfwd k' hk') (hpk_inc k' hk') hq_y
        (j := (batAt R θ k').dep - d_y - 1) (by omega) hq'
      have hzkids : z ∈ kidsF G ((q_y.dropLast ++ q'.tail).getD (d_y + ((batAt R θ k').dep - d_y - 1))
          (prd a₀ u (batAt R θ k').start))
          ((q_y.dropLast ++ q'.tail).getLastD (prd a₀ u (batAt R θ k').start)) := by
        rwa [hcat.2.2, hcat.2.1]
      have hext := fwdPath_extend G (hfwd k' hk') (hpk_inc k' hk') hcat.1 (by omega) hzkids
      have hdep_eq : d_y + ((batAt R θ k').dep - d_y - 1) + 1 = (batAt R θ k').dep := by omega
      rw [hdep_eq] at hext
      have hlast_z : ((q_y.dropLast ++ q'.tail) ++ [z]).getLastD (prd a₀ u (batAt R θ k').start) = z := by simp
      have hw_in_fwd : q'.getLastD p_y ∈ fwdSet G p_y y ((batAt R θ k').dep - d_y) := by
        unfold fwdSet; rw [mem_biUnion]
        exact ⟨(batAt R θ k').dep - d_y - 1, mem_range.2 (by omega), mem_image.2 ⟨q', hq', rfl⟩⟩
      have hadj_wz : G.Adj (q'.getLastD p_y) z := (SimpleGraph.mem_neighborFinset G _ _).1 (mem_erase.1 hz).2
      -- Case split on which piece `k''` of `bInt k` contains `z`:
      have hz_piece : ∃ k'' ≤ k, z ∈ F k'' ∧ (k'' < k → z ∈ P k'') := by
        rw [hbInt_eq, mem_union] at hzin
        rcases hzin with hret | hFk
        · rw [hret_eq, mem_biUnion] at hret
          obtain ⟨k'', hk'', hzP⟩ := hret; rw [mem_range] at hk''
          exact ⟨k'', le_of_lt hk'', (mem_sdiff.1 hzP).1, fun _ => hzP⟩
        · exact ⟨k, le_rfl, hFk, fun h => absurd h (lt_irrefl k)⟩
      obtain ⟨k'', hk''k, hzF, hzP⟩ := hz_piece
      rcases lt_trichotomy k'' k' with hlt | hk''eq | hgt
      · -- `k'' < k'`: `z ∈ P k'' ⊆ retInt k'`, impossible since `hext` has depth `T_{k'} ≥ 1` in `F k'`.
        have hz_inc : z ∈ insert a₀ (retInt G R θ a₀ x u k') :=
          mem_insert_of_mem (by rw [hret_eq, mem_biUnion]; exact ⟨k'', mem_range.2 hlt, hzP (by omega)⟩)
        exact ((hfwd k' hk').2.2 (batAt R θ k').dep (by omega) hb'.2.2.2 _ hext).2.1 (hlast_z.symm ▸ hz_inc)
      · -- `k'' = k'`: `z ∈ F k'` has depth `< T_{k'}`, contradicting `hext` at depth `T_{k'}` by injectivity.
        rcases hk''eq.symm with rfl
        unfold F fwdSet at hzF; rw [mem_biUnion] at hzF
        obtain ⟨j', hj', hzj'⟩ := hzF; rw [mem_range] at hj'; rw [mem_image] at hzj'
        obtain ⟨q2, hq2, hq2last⟩ := hzj'
        have heq := (hfwd k' hk').2.1 (batAt R θ k').dep hb'.2.2.2 j' (by omega) _ hext q2 hq2
          (hlast_z.trans hq2last.symm)
        have hl1 := (fwdPaths_props G hext).2.2.2.1
        have hl2 := (fwdPaths_props G hq2).2.2.2.1
        have := congrArg List.length heq; omega
      · -- `k' < k''`: `w = q'.getLastD p_y ∈ P k' ⊆ retInt k''`, and `G.Adj w z` with `z ∈ F k''`!
        have hwP : q'.getLastD p_y ∈ P k' := by
          have hp := (hfwd_sub_piece _ hw_in_fwd).1
          rwa [if_pos (by omega : k' < k)] at hp
        have hw_ret : q'.getLastD p_y ∈ retInt G R θ a₀ x u k'' := by
          rw [hret_eq, mem_biUnion]; exact ⟨k', mem_range.2 hgt, hwP⟩
        have hbr_eq := hbridge_F k'' hk''k (by omega) _ hw_ret z hzF hadj_wz
        -- Then `q'.getLastD p_y = prd a₀ u st_{k''} ∈ u`!
        have hpr_in_u : prd a₀ u (batAt R θ k'').start ∈ u := by
          have hk''_pos : 1 ≤ (batAt R θ k'').start := by
            have hstep := hst_step (by omega : k' + 1 < nBat R θ)
            have hle := hst_mono (by omega) (by omega) (show k' + 1 ≤ k'' by omega)
            omega
          rw [prd_eq_getElem hk''_pos (by have := hst_mono (by omega) hk hk''k; omega)]
          exact List.getElem_mem (by have := hst_mono (by omega) hk hk''k; omega)
        exact (hfwd_sub_piece _ hw_in_fwd).2 (hbr_eq.1 ▸ hpr_in_u)
    · intro w hw hwf
      exact (hfwd_sub_piece w hwf).2 (List.mem_reverse.1 hw)
  refine
    { tree := hbInt_tree
      sp_path := hsp_ipath
      reg_of_not_sp := fun y hy hy_not_sp => ?_
      sp_props := fun s hs => ?_
      len_bound := fun γ hγ => ?_ }
  · -- `reg_of_not_sp`: find piece `k'` containing `y`, apply `mk_anchor`.
    have hy_not_u : y ∉ u := fun h => hy_not_sp (List.mem_reverse.2 h)
    have hy_piece : ∃ k' ≤ k, y ∈ F k' ∧ (k' < k → y ∉ Dset k') := by
      rw [hbInt_eq, mem_union] at hy
      rcases hy with hret | hFk
      · rw [hret_eq, mem_biUnion] at hret
        obtain ⟨k', hk', hyP⟩ := hret; rw [mem_range] at hk'
        exact ⟨k', le_of_lt hk', (mem_sdiff.1 hyP).1, fun _ => (mem_sdiff.1 hyP).2⟩
      · exact ⟨k, le_rfl, hFk, fun h => absurd h (lt_irrefl k)⟩
    obtain ⟨k', hk'k, hyF, hy_notD⟩ := hy_piece
    have hb' := hbnd k' hk'k
    unfold F fwdSet at hyF; rw [mem_biUnion] at hyF
    obtain ⟨d_y, hd_lt, hyd⟩ := hyF; rw [mem_range] at hd_lt; rw [mem_image] at hyd
    obtain ⟨q_y, hq_y, hqy_last⟩ := hyd
    have hd_pos : 1 ≤ d_y := by
      by_contra h0
      have hd0 : d_y = 0 := by omega
      subst hd0; rw [fwdPaths_zero_eq G hq_y] at hqy_last
      have hst_le := hst_mono (by omega) hk hk'k
      have hv_u : vtx x u (batAt R θ k').start ∈ u := by
        rw [vtx_eq_getElem (by omega)]; exact List.getElem_mem (by omega)
      exact hy_not_u (hqy_last ▸ hv_u)
    have hnot_pref : ∀ hk' : k' < k, ¬ (routeSeg a₀ u (batAt R θ k').start (batAt R θ k').len <+: q_y) :=
      fun hk' hpref => hy_notD hk' ((hDset_iff k' hk' y).2 ⟨d_y, hd_lt, q_y, hq_y, hpref, hqy_last⟩)
    obtain ⟨hanc, hout⟩ := mk_anchor k' hk'k d_y hd_pos hd_lt q_y hq_y (by rwa [hqy_last]) hnot_pref
    rw [hqy_last] at hanc hout
    exact ⟨q_y.getD d_y (prd a₀ u (batAt R θ k').start), (batAt R θ k').dep - d_y, hanc, hout⟩
  · -- `sp_props`: `u.reverse[s]` (`s + 1 < u.reverse.length`, so `u.reverse[s] = u[st_k - s]` with `1 ≤ st_k - s ≤ st_k`).
    have hslen : s + 1 < u.length := by simpa using hs
    set t := (batAt R θ k).start - s with htdef
    have ht_pos : 1 ≤ t := by omega
    have ht_le : t ≤ (batAt R θ k).start := by omega
    have hsp_eq : u.reverse[s]'(by simpa using (lt_trans (Nat.lt_succ_self s) hs)) = u[t]'(by omega) := by
      rw [List.getElem_reverse]; congr 1; omega
    have hsp_next_eq : u.reverse[s + 1]'hs = u[t - 1]'(by omega) := by
      rw [List.getElem_reverse]; congr 1; omega
    have hu_notO : u[t]'(by omega) ∉ O :=
      (hlive k le_rfl).1 _ (getElem_mem_take_tail hu_len ht_pos ht_le)
    -- Split `s = 0` (`t = st_k`, batch `k`) vs `s > 0` (`t < st_k`, some batch `k' < k`).
    by_cases hs0 : s = 0
    · subst hs0
      have ht_eq : t = (batAt R θ k).start := by omega
      have hsp0 : u.reverse[0]'(by simpa using (lt_trans (Nat.lt_succ_self 0) hs)) = vtx x u (batAt R θ k).start := by
        rw [hsp_eq, vtx_eq_getElem (by omega)]; congr 1
      have hsp1 : u.reverse[1]'hs = prd a₀ u (batAt R θ k).start := by
        rw [hsp_next_eq, prd_eq_getElem (by omega) (by omega)]; congr 1
      have hdeg_k : G.degree (vtx x u (batAt R θ k).start) = d + 1 := by
        have h := (hfwd k le_rfl).1 0 (by omega) _ (fwdPaths_zero_mem G (hadj_k k le_rfl))
        rwa [List.getLastD_eq_getLast?, List.getLast?_cons_cons, List.getLast?_singleton, Option.getD_some] at h
      refine ⟨by rwa [hsp_eq], by rwa [hsp0], fun z hadj_z hz_ne _ => ?_⟩
      rw [hsp0] at hadj_z ⊢
      rw [hsp1] at hz_ne
      have hzkids : z ∈ kidsF G (prd a₀ u (batAt R θ k).start) (vtx x u (batAt R θ k).start) := by
        unfold kidsF; rw [mem_erase, SimpleGraph.mem_neighborFinset]; exact ⟨hz_ne, hadj_z⟩
      have hqz : [prd a₀ u (batAt R θ k).start, vtx x u (batAt R θ k).start, z] ∈
          SCLarge.fwdPaths G (prd a₀ u (batAt R θ k).start) (vtx x u (batAt R θ k).start) 1 :=
        fwdPath_extend G (hfwd k le_rfl) (hpk_inc k le_rfl) (fwdPaths_zero_mem G (hadj_k k le_rfl))
          (by omega) hzkids
      have hz_not_u : z ∉ u := by
        intro hzu
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hzu
        by_cases hidx_eq : idx = (batAt R θ k).start
        · subst hidx_eq; rw [← vtx_eq_getElem (by omega)] at hadj_z; exact G.ne_of_adj hadj_z rfl
        · have hu_ret : u[idx]'hidx ∈ retInt G R θ a₀ x u k := by
            obtain ⟨j', hj'k, hj'1, hj'2⟩ := exists_bat_of_lt hc0 (by omega) hθ hk (by omega : idx < (batAt R θ k).start)
            have hbj' := hbnd j' (le_of_lt hj'k)
            rw [hret_eq, mem_biUnion]
            refine ⟨j', mem_range.2 hj'k, mem_sdiff.2 ⟨?_, fun hD => ?_⟩⟩
            · unfold F fwdSet; rw [mem_biUnion]
              refine ⟨idx - (batAt R θ j').start, mem_range.2 (by omega), mem_image.2
                ⟨routeSeg a₀ u (batAt R θ j').start (idx - (batAt R θ j').start),
                  routeSeg_mem_fwdPaths G hRow.dart hu (by omega), ?_⟩⟩
              rw [routeSeg_getLastD (x := x) hu_len (by omega), Nat.add_sub_of_le hj'1, vtx_eq_getElem (by omega)]
            · obtain ⟨j2, _, q2, hq2, hpref2, hq2last⟩ := (hDset_iff j' hj'k _).1 hD
              have hseg := routeSeg_mem_fwdPaths G hRow.dart hu (t₀ := (batAt R θ j').start)
                (j := idx - (batAt R θ j').start) (by omega)
              have hseg_last : (routeSeg a₀ u (batAt R θ j').start (idx - (batAt R θ j').start)).getLastD
                  (prd a₀ u (batAt R θ j').start) = u[idx]'hidx := by
                rw [routeSeg_getLastD (x := x) hu_len (by omega), Nat.add_sub_of_le hj'1, vtx_eq_getElem (by omega)]
              have heq := (hfwd j' (le_of_lt hj'k)).2.1 j2 (by omega) (idx - (batAt R θ j').start) (by omega)
                q2 hq2 _ hseg (hq2last.trans hseg_last.symm)
              have h1 := hpref2.length_le
              have h2 := (fwdPaths_props G (hseg_next j' hj'k).1).2.2.2.1
              have h3 := (fwdPaths_props G hseg).2.2.2.1
              rw [heq, h3, h2] at h1; omega
          exact ((hfwd k le_rfl).2.2 1 le_rfl (by omega) _ hqz).2.1 (mem_insert_of_mem hu_ret)
      have hbk := hbnd k le_rfl
      obtain ⟨hanc, hout⟩ := mk_anchor k le_rfl 1 le_rfl (by omega) _ hqz (by simpa using hz_not_u)
        (fun hlt => absurd hlt (lt_irrefl k))
      simp only [List.getLastD_eq_getLast?, List.getLast?_cons_cons, List.getLast?_singleton,
        Option.getD_some, List.getD_cons_succ, List.getD_cons_zero] at hanc hout
      exact ⟨regAnchor_mem_I G hanc, fun h => hz_not_u (List.mem_reverse.1 h),
        (batAt R θ k).dep - 1, by omega, hanc, hout⟩
    · -- `s ≥ 1`: `t < st_k`, so `t` lies in some batch `k' < k`.
      have ht_lt : t < (batAt R θ k).start := by omega
      obtain ⟨k', hk'k, hk'1, hk'2⟩ := exists_bat_of_lt hc0 (by omega) hθ hk ht_lt
      have hb' := hbnd k' (le_of_lt hk'k)
      set d_t := t - (batAt R θ k').start with hdtdef
      have hseg_t := routeSeg_mem_fwdPaths G hRow.dart hu (t₀ := (batAt R θ k').start) (j := d_t) (by omega)
      have hseg_t_last : (routeSeg a₀ u (batAt R θ k').start d_t).getLastD
          (prd a₀ u (batAt R θ k').start) = u[t]'(by omega) := by
        rw [routeSeg_getLastD (x := x) hu_len (by omega), Nat.add_sub_of_le hk'1, vtx_eq_getElem (by omega)]
      have hseg_t_prev : (routeSeg a₀ u (batAt R θ k').start d_t).getD d_t
          (prd a₀ u (batAt R θ k').start) = u[t - 1]'(by omega) := by
        rw [routeSeg_prev (x := x) hu_len (by omega), Nat.add_sub_of_le hk'1, prd_eq_getElem ht_pos (by omega)]
      have hsp_prev_eq : u.reverse[s - 1]'(by simp; omega) = u[t + 1]'(by omega) := by
        rw [List.getElem_reverse]; congr 1; omega
      have hdeg_t : G.degree (u[t]'(by omega)) = d + 1 := by
        have := (hfwd k' (le_of_lt hk'k)).1 d_t (by omega) _ hseg_t
        rwa [hseg_t_last] at this
      refine ⟨by rwa [hsp_eq], by rwa [hsp_eq], fun z hadj_z hz_ne hz_prev => ?_⟩
      have hz_ne_prev : z ≠ u[t + 1]'(by omega) := by
        rcases hz_prev with h0 | hne
        · exact absurd h0 hs0
        · rwa [hsp_prev_eq] at hne
      rw [hsp_eq] at hadj_z ⊢
      rw [hsp_next_eq] at hz_ne
      have hzkids : z ∈ kidsF G ((routeSeg a₀ u (batAt R θ k').start d_t).getD d_t
          (prd a₀ u (batAt R θ k').start))
          ((routeSeg a₀ u (batAt R θ k').start d_t).getLastD (prd a₀ u (batAt R θ k').start)) := by
        unfold kidsF; rw [hseg_t_prev, hseg_t_last, mem_erase, SimpleGraph.mem_neighborFinset]
        exact ⟨hz_ne, hadj_z⟩
      have hqz := fwdPath_extend G (hfwd k' (le_of_lt hk'k)) (hpk_inc k' (le_of_lt hk'k)) hseg_t
        (by omega) hzkids
      have hqz_last : (routeSeg a₀ u (batAt R θ k').start d_t ++ [z]).getLastD
          (prd a₀ u (batAt R θ k').start) = z := by simp
      have hqz_prev : (routeSeg a₀ u (batAt R θ k').start d_t ++ [z]).getD (d_t + 1)
          (prd a₀ u (batAt R θ k').start) = u[t]'(by omega) := by
        have hl := (fwdPaths_props G hseg_t).2.2.2.1
        rw [List.getD_eq_getElem _ _ (by simp [hl]),
          List.getElem_append_left (by omega : d_t + 1 < (routeSeg a₀ u (batAt R θ k').start d_t).length),
          ← getLastD_eq_getElem_of_len _ hl, hseg_t_last]
      have hz_not_pref : ¬ (routeSeg a₀ u (batAt R θ k').start (batAt R θ k').len <+:
          routeSeg a₀ u (batAt R θ k').start d_t ++ [z]) := by
        intro hpref
        have hl1 := (fwdPaths_props G (hseg_next k' hk'k).1).2.2.2.1
        have hl2 := (fwdPaths_props G hqz).2.2.2.1
        have hlen_le := hpref.length_le
        have hd_eq : d_t + 1 = (batAt R θ k').len := by omega
        have heq_list : routeSeg a₀ u (batAt R θ k').start (batAt R θ k').len =
            routeSeg a₀ u (batAt R θ k').start d_t ++ [z] := hpref.eq_of_length (by omega)
        have h1 := congrArg (fun l => l.getLastD (prd a₀ u (batAt R θ k').start)) heq_list
        rw [hqz_last, (hseg_next k' hk'k).2.1, vtx_eq_getElem (by have := hst_mono (by omega) hk (show k' + 1 ≤ k by omega); omega)] at h1
        have hstep := hst_step (by omega : k' + 1 < nBat R θ)
        have : (batAt R θ (k' + 1)).start = t + 1 := by omega
        exact hz_ne_prev (h1.symm.trans (by congr 1))
      have hz_not_u : z ∉ u := by
        intro hzu
        obtain ⟨idx, hidx, hzu_eq⟩ := List.mem_iff_getElem.1 hzu
        by_cases h1 : idx < (batAt R θ k').start
        · obtain ⟨j', hj'k', hj'1, hj'2⟩ := exists_bat_of_lt hc0 (by omega) hθ (by omega) h1
          have hbj' := hbnd j' (by omega)
          have hu_ret : u[idx]'hidx ∈ retInt G R θ a₀ x u k' := by
            rw [hret_eq, mem_biUnion]
            refine ⟨j', mem_range.2 hj'k', mem_sdiff.2 ⟨?_, fun hD => ?_⟩⟩
            · unfold F fwdSet; rw [mem_biUnion]
              refine ⟨idx - (batAt R θ j').start, mem_range.2 (by omega), mem_image.2
                ⟨routeSeg a₀ u (batAt R θ j').start (idx - (batAt R θ j').start),
                  routeSeg_mem_fwdPaths G hRow.dart hu (by omega), ?_⟩⟩
              rw [routeSeg_getLastD (x := x) hu_len (by omega), Nat.add_sub_of_le hj'1, vtx_eq_getElem (by omega)]
            · obtain ⟨j2, _, q2, hq2, hpref2, hq2last⟩ := (hDset_iff j' (by omega) _).1 hD
              have hseg := routeSeg_mem_fwdPaths G hRow.dart hu (t₀ := (batAt R θ j').start)
                (j := idx - (batAt R θ j').start) (by omega)
              have hseg_last : (routeSeg a₀ u (batAt R θ j').start (idx - (batAt R θ j').start)).getLastD
                  (prd a₀ u (batAt R θ j').start) = u[idx]'hidx := by
                rw [routeSeg_getLastD (x := x) hu_len (by omega), Nat.add_sub_of_le hj'1, vtx_eq_getElem (by omega)]
              have heq := (hfwd j' (by omega)).2.1 j2 (by omega) (idx - (batAt R θ j').start) (by omega)
                q2 hq2 _ hseg (hq2last.trans hseg_last.symm)
              have ha := hpref2.length_le
              have hb := (fwdPaths_props G (hseg_next j' (by omega)).1).2.2.2.1
              have hc' := (fwdPaths_props G hseg).2.2.2.1
              rw [heq, hc', hb] at ha; omega
          exact ((hfwd k' (le_of_lt hk'k)).2.2 (d_t + 1) (by omega) (by omega) _ hqz).2.1
            (mem_insert_of_mem (by rwa [hqz_last, ← hzu_eq]))
        · by_cases h2 : idx < (batAt R θ k').start + (batAt R θ k').len
          · have hseg := routeSeg_mem_fwdPaths G hRow.dart hu (t₀ := (batAt R θ k').start)
              (j := idx - (batAt R θ k').start) (by omega)
            have hseg_last : (routeSeg a₀ u (batAt R θ k').start (idx - (batAt R θ k').start)).getLastD
                (prd a₀ u (batAt R θ k').start) = u[idx]'hidx := by
              rw [routeSeg_getLastD (x := x) hu_len (by omega), Nat.add_sub_of_le (by omega), vtx_eq_getElem (by omega)]
            have heq := (hfwd k' (le_of_lt hk'k)).2.1 (d_t + 1) (by omega) (idx - (batAt R θ k').start)
              (by omega) _ hqz _ hseg (hqz_last.trans (hzu_eq.symm.trans hseg_last.symm))
            have hlen_eq := congrArg List.length heq
            have hl1 := (fwdPaths_props G hqz).2.2.2.1
            have hl2 := (fwdPaths_props G hseg).2.2.2.1
            rw [hl1, hl2] at hlen_eq
            have hidx_eq : idx = t + 1 := by omega
            exact hz_ne_prev (hzu_eq.symm.trans (by congr 1))
          · -- `idx ≥ st_{k'} + len_{k'} = st_{k'+1}`: `u[idx]` is in `F k''` for some `k'' > k'`, while `z ∈ P k' ⊆ retInt k''`!
            have hzP : z ∈ P k' := by
              refine mem_sdiff.2 ⟨?_, fun hD => ?_⟩
              · unfold F fwdSet; rw [mem_biUnion]
                exact ⟨d_t + 1, mem_range.2 (by omega), mem_image.2 ⟨_, hqz, hqz_last⟩⟩
              · obtain ⟨j2, _, q2, hq2, hpref2, hq2last⟩ := (hDset_iff k' hk'k z).1 hD
                have heq := (hfwd k' (le_of_lt hk'k)).2.1 (d_t + 1) (by omega) j2 (by omega) _ hqz q2 hq2
                  (hqz_last.trans hq2last.symm)
                exact hz_not_pref (heq ▸ hpref2)
            have hstep := hst_step (by omega : k' + 1 < nBat R θ)
            have hbk := hbnd k le_rfl
            rcases (show idx ≤ (batAt R θ k).start by omega).eq_or_lt with rfl | hidx_lt
            · have h1 : u[(batAt R θ k).start]'hidx ∈ F k := by
                rw [← vtx_eq_getElem (by omega)]
                unfold F fwdSet; rw [mem_biUnion]
                exact ⟨0, mem_range.2 (by omega), mem_image.2 ⟨_, fwdPaths_zero_mem G (hadj_k k le_rfl), rfl⟩⟩
              have h2 : u[(batAt R θ k).start]'hidx ∈ retInt G R θ a₀ x u k := by
                rw [hret_eq, mem_biUnion]; exact ⟨k', mem_range.2 hk'k, hzu_eq ▸ hzP⟩
              exact Finset.disjoint_left.1 (hdisj_F k le_rfl) h2 h1
            · obtain ⟨k'', hk''k, hk''1, hk''2⟩ := exists_bat_of_lt hc0 (by omega) hθ hk hidx_lt
              have hk'lt'' : k' < k'' := by
                by_contra hle
                have : (batAt R θ k'').start + (batAt R θ k'').len ≤ (batAt R θ (k' + 1)).start := by
                  by_cases heq : k'' = k'
                  · subst heq; exact le_of_eq hstep
                  · rw [hst_step (by omega : k'' + 1 < nBat R θ)]
                    exact hst_mono (by omega) (by omega) (by omega)
                omega
              have h1 : u[idx]'hidx ∈ F k'' := by
                have hb'' := hbnd k'' (le_of_lt hk''k)
                unfold F fwdSet; rw [mem_biUnion]
                refine ⟨idx - (batAt R θ k'').start, mem_range.2 (by omega), mem_image.2
                  ⟨routeSeg a₀ u (batAt R θ k'').start (idx - (batAt R θ k'').start),
                    routeSeg_mem_fwdPaths G hRow.dart hu (by omega), ?_⟩⟩
                rw [routeSeg_getLastD (x := x) hu_len (by omega), Nat.add_sub_of_le hk''1, vtx_eq_getElem (by omega)]
              have h2 : u[idx]'hidx ∈ retInt G R θ a₀ x u k'' := by
                rw [hret_eq, mem_biUnion]; exact ⟨k', mem_range.2 hk'lt'', hzu_eq ▸ hzP⟩
              exact Finset.disjoint_left.1 (hdisj_F k'' (le_of_lt hk''k)) h2 h1
      obtain ⟨hanc, hout⟩ := mk_anchor k' (le_of_lt hk'k) (d_t + 1) (by omega) (by omega) _ hqz
        (by rwa [hqz_last]) (fun _ => hz_not_pref)
      rw [hqz_last, hqz_prev] at hanc hout
      exact ⟨regAnchor_mem_I G hanc, fun h => hz_not_u (List.mem_reverse.1 h),
        (batAt R θ k').dep - (d_t + 1), by omega, hanc, hout⟩
  · -- `len_bound`: every `γ ∈ ipath G (bInt k) r` has `γ.length - 1 ≤ st_k + 3 * R ≤ (10 * K / c0 + 3) * R`.
    set y := γ.getLastD (vtx x u (batAt R θ k).start) with hydef
    have hst_tot : ((batAt R θ k).start : ℝ) ≤ (10 * (K : ℝ) / c0) * (R : ℝ) := by
      have h1 : (batAt R θ k).start ≤ totLen θ := by
        have := batAt_start_add_len_le_totLen hc0 (by omega) hθ hk; omega
      exact (Nat.cast_le.2 h1).trans (totLen_le_mul_R hc0 hθ)
    suffices γ.length - 1 ≤ (batAt R θ k).start + 3 * R by
      have hcast : ((γ.length - 1 : ℕ) : ℝ) ≤ ((batAt R θ k).start : ℝ) + 3 * (R : ℝ) := by
        exact_mod_cast this
      linarith
    by_cases hyu : y ∈ u
    · obtain ⟨t, ht, hyt⟩ := List.mem_iff_getElem.1 hyu
      have hpref : u.reverse.take ((batAt R θ k).start - t + 1) ∈
          ipath G (bInt G R θ a₀ x u k) (vtx x u (batAt R θ k).start) :=
        prefix_mem_ipath G hsp_ipath (List.take_prefix _ _) (by
          intro h; have := congrArg List.length h; simp [hu_len] at this)
      have hpref_last : (u.reverse.take ((batAt R θ k).start - t + 1)).getLastD
          (vtx x u (batAt R θ k).start) = y := by
        have hl : (u.reverse.take ((batAt R θ k).start - t + 1)).length = (batAt R θ k).start - t + 1 := by
          rw [List.length_take, List.length_reverse, hu_len]; omega
        rw [getLastD_eq_getElem_of_len _ hl, List.getElem_take, List.getElem_reverse]
        rw [← hyt]; congr 1; omega
      have hγ_eq := hbInt_tree.uniq γ hγ _ hpref hpref_last.symm
      rw [hγ_eq, List.length_take]; simp [hu_len]; omega
    · -- `y ∉ u`: `y ∈ F k'` (and `y ∉ Dset k'` if `k' < k`) for some `k' ≤ k`.
      have hy_in := getLastD_mem_I G hγ
      have hy_piece : ∃ k' ≤ k, y ∈ F k' ∧ (k' < k → y ∉ Dset k') := by
        rw [hbInt_eq, mem_union] at hy_in
        rcases hy_in with hret | hFk
        · rw [hret_eq, mem_biUnion] at hret
          obtain ⟨k', hk', hyP⟩ := hret; rw [mem_range] at hk'
          exact ⟨k', le_of_lt hk', (mem_sdiff.1 hyP).1, fun _ => (mem_sdiff.1 hyP).2⟩
        · exact ⟨k, le_rfl, hFk, fun h => absurd h (lt_irrefl k)⟩
      obtain ⟨k', hk'k, hyF, hy_notD⟩ := hy_piece
      have hb' := hbnd k' hk'k
      unfold F fwdSet at hyF; rw [mem_biUnion] at hyF
      obtain ⟨d_y, hd_lt, hyd⟩ := hyF; rw [mem_range] at hd_lt; rw [mem_image] at hyd
      obtain ⟨q_y, hq_y, hqy_last⟩ := hyd
      -- Find the last index `j₀ ≤ d_y` along `q_y` where `q_y[j₀ + 1] ∈ u` (note `j₀ = 0` gives `v_{k'} ∈ u`).
      have hq_len := (fwdPaths_props G hq_y).2.2.2.1
      have hq_1 : q_y[1]'(by omega) = vtx x u (batAt R θ k').start := by
        have h1 := (fwdPaths_props G hq_y).2.2.2.2.1
        rw [List.getElem?_eq_getElem (by omega : 1 < q_y.length)] at h1
        exact Option.some.inj h1
      have hst_k'_le : (batAt R θ k').start ≤ (batAt R θ k).start := hst_mono (by omega) hk hk'k
      have h0_in_u : q_y[1]'(by omega) ∈ u := by
        rw [hq_1, vtx_eq_getElem (by omega)]; exact List.getElem_mem (by omega)
      -- Let `S_u := (range (d_y + 1)).filter (fun j => q_y[j + 1] ∈ u)`. It is nonempty (0 ∈ S_u); take max `j₀`.
      let Su := (range (d_y + 1)).filter (fun j => q_y.getD (j + 1) x ∈ u)
      have hSu_ne : Su.Nonempty := ⟨0, mem_filter.2 ⟨mem_range.2 (Nat.succ_pos _), by
        rwa [List.getD_eq_getElem _ _ (by omega : 1 < q_y.length)]⟩⟩
      set j₀ := Su.max' hSu_ne with hj0def
      have hj₀_mem : j₀ ∈ Su := Finset.max'_mem Su hSu_ne
      have hj₀_le : j₀ ≤ d_y := Nat.lt_succ_iff.1 (mem_range.1 (mem_filter.1 hj₀_mem).1)
      have hj₀_u : q_y[j₀ + 1]'(by omega) ∈ u := by
        have := (mem_filter.1 hj₀_mem).2
        rwa [List.getD_eq_getElem _ _ (by omega : j₀ + 1 < q_y.length)] at this
      have hgt_not_u : ∀ (j : ℕ), j₀ < j → ∀ (hj2 : j ≤ d_y), q_y[j + 1]'(by omega) ∉ u := by
        intro j hj1 hj2 hmem
        have hj_in : j ∈ Su := mem_filter.2 ⟨mem_range.2 (by omega), by
          rwa [List.getD_eq_getElem _ _ (by omega : j + 1 < q_y.length)]⟩
        have hle := Finset.le_max' Su j hj_in
        rw [← hj0def] at hle; omega
      obtain ⟨t₀, ht₀, hqt₀⟩ := List.mem_iff_getElem.1 hj₀_u
      -- Build the simple path `pref ++ suf` in `bInt k` from `r` to `y`:
      -- `pref = u.reverse.take (st_k - t₀ + 1)` (ends at `u[t₀] = q_y[j₀ + 1]`),
      -- `suf = q_y.drop (j₀ + 2)` (all vertices `∉ u`, all in `bInt k`!).
      set pref := u.reverse.take ((batAt R θ k).start - t₀ + 1) with hprefdef
      set suf := q_y.drop (j₀ + 2) with hsufdef
      have hpref_ip : pref ∈ ipath G (bInt G R θ a₀ x u k) (vtx x u (batAt R θ k).start) :=
        prefix_mem_ipath G hsp_ipath (List.take_prefix _ _) (by
          intro h; have := congrArg List.length h; simp [hprefdef, hu_len] at this)
      have hpref_len : pref.length = (batAt R θ k).start - t₀ + 1 := by
        rw [hprefdef, List.length_take, List.length_reverse, hu_len]; omega
      have hpref_last : pref.getLastD (vtx x u (batAt R θ k).start) = q_y[j₀ + 1]'(by omega) := by
        rw [getLastD_eq_getElem_of_len _ hpref_len]
        have h1 : pref[(batAt R θ k).start - t₀]'(by omega) =
            u.reverse[(batAt R θ k).start - t₀]'(by rw [List.length_reverse, hu_len]; omega) := by
          dsimp only [pref]; rw [List.getElem_take]
        rw [h1, List.getElem_reverse, ← hqt₀]; congr 1; omega
      have hsuf_len : suf.length = d_y - j₀ := by simp [hsufdef, hq_len]
      have hsuf_in_bInt : ∀ m (hm : m < suf.length), suf[m] ∈ bInt G R θ a₀ x u k ∧ suf[m] ∉ u := by
        intro m hm
        have hidx_eq : suf[m]'hm = q_y[j₀ + 2 + m]'(by omega) := List.getElem_drop
        rw [hidx_eq]
        have hnot_u : q_y[j₀ + 2 + m]'(by omega) ∉ u := by
          have hidx2 : j₀ + 1 + m + 1 = j₀ + 2 + m := by omega
          simpa [hidx2] using hgt_not_u (j₀ + 1 + m) (by omega) (by omega)
        refine ⟨?_, hnot_u⟩
        have htake_m := fwdPath_take G hq_y (j := j₀ + 1 + m) (by omega)
        have htake_last : (q_y.take (j₀ + 1 + m + 2)).getLastD (prd a₀ u (batAt R θ k').start) =
            q_y[j₀ + 2 + m]'(by omega) := by
          have hl : (q_y.take (j₀ + 1 + m + 2)).length = j₀ + 1 + m + 2 := by
            simp [Nat.min_eq_left (by omega : j₀ + 1 + m + 2 ≤ q_y.length)]
          rw [getLastD_eq_getElem_of_len _ hl, List.getElem_take]; congr 1; omega
        have hF : q_y[j₀ + 2 + m]'(by omega) ∈ F k' := by
          unfold F fwdSet; rw [mem_biUnion]
          exact ⟨j₀ + 1 + m, mem_range.2 (by omega), mem_image.2 ⟨_, htake_m, htake_last⟩⟩
        by_cases hk'lt : k' < k
        · rw [hbInt_eq]; apply mem_union_left; rw [hret_eq, mem_biUnion]
          refine ⟨k', mem_range.2 hk'lt, mem_sdiff.2 ⟨hF, fun hD => hy_notD hk'lt ?_⟩⟩
          obtain ⟨j2, _, q2, hq2, hpref2, hq2last⟩ := (hDset_iff k' hk'lt _).1 hD
          have heq := (hfwd k' hk'k).2.1 (j₀ + 1 + m) (by omega) j2 (by omega) _ htake_m q2 hq2
            (htake_last.trans hq2last.symm)
          rw [← heq] at hpref2
          exact (hDset_iff k' hk'lt y).2 ⟨d_y, hd_lt, q_y, hq_y, hpref2.trans (List.take_prefix _ _), hqy_last⟩
        · have heq : k' = k := by omega
          subst heq; rw [hbInt_eq]; exact mem_union_right _ hF
      have hcat_ip : pref ++ suf ∈ ipath G (bInt G R θ a₀ x u k) (vtx x u (batAt R θ k).start) := by
        obtain ⟨⟨hhp, hndp, hchp⟩, hallp⟩ := (mem_ipath G).1 hpref_ip
        obtain ⟨_, hndq, hchq, _, _, _⟩ := fwdPaths_props G hq_y
        rw [mem_ipath]
        refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
        · have hne := ne_nil_of_mem_ipath G hpref_ip
          rw [List.head?_append_of_ne_nil _ hne]; exact hhp
        · rw [List.nodup_append]
          refine ⟨hndp, hndq.drop, fun a ha b hb => ?_⟩
          intro heq; subst heq
          obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 hb
          exact (hsuf_in_bInt m hm).2 (List.mem_reverse.1 (List.mem_of_mem_take ha))
        · rw [List.isChain_append]
          refine ⟨hchp, (List.isChain_append.1 (by rwa [List.take_append_drop (j₀ + 2) q_y])).2.1,
            fun a ha b hb => ?_⟩
          have hsuf_ne : suf ≠ [] := by intro h; rw [h] at hb; simp at hb
          have hj0_lt : j₀ < d_y := by have := List.length_pos_iff.2 hsuf_ne; omega
          have ha_eq : a = q_y[j₀ + 1]'(by omega) := by
            have hne := ne_nil_of_mem_ipath G hpref_ip
            rw [← hpref_last]
            exact ((Walks.getLastD_eq_iff hne).2 (Option.mem_def.1 ha)).symm
          have hb_eq : b = q_y[j₀ + 2]'(by omega) := by
            have h0lt : 0 < suf.length := List.length_pos_iff.2 hsuf_ne
            have hb0 : b = suf[0]'h0lt := by
              have hhd := Option.mem_def.1 hb
              rw [List.head?_eq_getElem?, List.getElem?_eq_getElem h0lt] at hhd
              exact (Option.some.inj hhd).symm
            rw [hb0]
            have h1 : suf[0]'h0lt = q_y[j₀ + 2 + 0]'(by omega) := by
              dsimp only [suf]; rw [List.getElem_drop]
            exact h1
          rw [ha_eq, hb_eq]
          exact List.isChain_iff_getElem.1 hchq (j₀ + 1) (by omega)
        · intro w hw
          rcases List.mem_append.1 hw with hw | hw
          · exact hallp w hw
          · obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.1 hw
            exact (hsuf_in_bInt m hm).1
      have hcat_last : (pref ++ suf).getLastD (vtx x u (batAt R θ k).start) = y := by
        by_cases hsuf0 : suf = []
        · have hj0_eq : j₀ = d_y := by have := congrArg List.length hsuf0; simp [hsuf_len] at this; omega
          rw [hsuf0, List.append_nil, hpref_last, ← hqy_last, getLastD_eq_getElem_of_len _ hq_len]
          congr 1; omega
        · have hsuf_last : suf.getLastD (vtx x u (batAt R θ k).start) = y := by
            rw [getLastD_eq_getElem_of_len (n := d_y - j₀ - 1) _ (by have := List.length_pos_iff.2 hsuf0; omega)]
            have h1 : suf[d_y - j₀ - 1]'(by have := List.length_pos_iff.2 hsuf0; omega) =
                q_y[j₀ + 2 + (d_y - j₀ - 1)]'(by have := List.length_pos_iff.2 hsuf0; omega) := by
              dsimp only [suf]; rw [List.getElem_drop]
            rw [h1, ← hqy_last, getLastD_eq_getElem_of_len _ hq_len]; congr 1
            have := List.length_pos_iff.2 hsuf0; omega
          rw [List.getLastD_eq_getLast?, List.getLast?_append_of_ne_nil _ hsuf0,
            ← List.getLastD_eq_getLast?]
          exact hsuf_last
      have hγ_eq := hbInt_tree.uniq γ hγ (pref ++ suf) hcat_ip hcat_last.symm
      rw [hγ_eq, List.length_append, hpref_len, hsuf_len]
      omega

/-- Relationship between `γ_in` in `bInt k` and `γ_w` in `I_w`: when `γ_in.getLastD r_b ∈ I_w`,
`γ_w` is literally `γ_in.drop i`, with the same remaining length to the endpoint (`overlap.md:98`). -/
lemma Iw_path_eq_drop {d : ℕ} {lamLo Cb c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 2 ≤ R)
    {lam : V → ℝ} {O : Finset V} {W : V → ℝ} {a₀ x : V}
    (hRow : RowOK G d lamLo Cb lam O W a₀ x)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {k : ℕ} (hk : k < nBat R θ)
    {u : List V} (hu : u ∈ rtPre G a₀ x (batAt R θ k).start)
    (hlive : liveAt G d c0 W O R θ a₀ x u k)
    {i : ℕ} (hi : i ∈ Icc 1 (batAt R θ k).len)
    {w : List V} (hw : w ∈ extSet G a₀ x u i)
    {γ_in : List V} (hγ_in : γ_in ∈ ipath G (bInt G R θ a₀ x u k) (vtx x u (batAt R θ k).start))
    {γ_w : List V}
    (hγ_w : γ_w ∈ ipath G (fwdSet G (vtx x w ((batAt R θ k).start + i - 1))
      (vtx x w ((batAt R θ k).start + i)) ((batAt R θ k).dep - i))
      (vtx x w ((batAt R θ k).start + i)))
    (hlast : γ_w.getLastD (vtx x w ((batAt R θ k).start + i)) =
      γ_in.getLastD (vtx x u (batAt R θ k).start)) :
    i < γ_in.length ∧ γ_w = γ_in.drop i := by
  have hspec_b := bInt_spec G hc0 hR hRow hθ hk hu hlive
  have hspec_w := Iw_spec G hc0 hR hRow hθ hk hu hlive hi hw
  set st := (batAt R θ k).start with hstdef
  set T_k := (batAt R θ k).dep with hTkdef
  set p_k := prd a₀ u st with hpkdef
  set r_b := vtx x u st with hrbdef
  set r_w := vtx x w (st + i) with hrwdef
  set p_w := vtx x w (st + i - 1) with hpwdef
  have hbnd := batAt_bounds hc0 (by omega) hθ hk
  have hi1 : 1 ≤ i := (mem_Icc.1 hi).1
  have hilen : i ≤ (batAt R θ k).len := (mem_Icc.1 hi).2
  have hu_len : u.length = st + 1 := (rtPre_props G hu).2.2.2.1
  have hw_rt : w ∈ rtPre G a₀ x (st + i) := by
    unfold extSet at hw; rw [mem_filter] at hw; simpa [hu_len] using hw.1
  have hu_pref_w : u <+: w := (mem_filter.1 hw).2
  have hw_len := (rtPre_props G hw_rt).2.2.2.1
  have hvtx_u_w : ∀ t ≤ st, vtx x w t = vtx x u t := fun t ht => by
    obtain ⟨suf, rfl⟩ := hu_pref_w
    rw [vtx_eq_getElem (by simp [hu_len]; omega), List.getElem_append_left (by omega),
      vtx_eq_getElem (by omega)]
  have hprd_u_w : prd a₀ w st = p_k := by
    by_cases hst0 : st = 0
    · simp [hst0, prd, hpkdef]
    · rw [hpkdef, prd_eq_getElem (by omega) (by omega), prd_eq_getElem (by omega) (by omega)]
      obtain ⟨suf, rfl⟩ := hu_pref_w; exact List.getElem_append_left (by omega)
  have hfwd_k : chkFwd G d O (insert a₀ (retInt G R θ a₀ x u k)) p_k r_b (3 * R) := (hlive k le_rfl).2.2
  have hpk_inc : p_k ∈ insert a₀ (retInt G R θ a₀ x u k) := by
    have := prd_mem_inc_gen G hc0 (by omega) hθ hRow.dart (k' := k) (le_of_lt hk) hu
      (by simp [Nat.ne_of_lt hk, hstdef])
    simpa [Nat.ne_of_lt hk, hpkdef] using this
  -- Build the prefix `q_pre = (routeSeg a₀ w st i).tail.dropLast` of length `i` from `r_b` to `p_w`.
  set q_w := routeSeg a₀ w st i with hqwdef
  have hqw_mem : q_w ∈ SCLarge.fwdPaths G p_k r_b i := by
    have h := routeSeg_mem_fwdPaths G hRow.dart hw_rt (t₀ := st) (j := i) le_rfl
    rwa [hprd_u_w, hvtx_u_w st le_rfl] at h
  have hqw_last : q_w.getLastD p_k = r_w := routeSeg_getLastD (a₀ := a₀) hw_len le_rfl p_k
  have hqw_prev : q_w.getD i p_k = p_w := by
    have h := routeSeg_prev (a₀ := a₀) (x := x) hw_len (t₀ := st) (j := i) le_rfl p_k
    rw [prd_eq_getElem (by omega) (by omega), ← vtx_eq_getElem (by omega)] at h; exact h
  set pre_v := q_w.tail.dropLast with hprevdef
  have hpre_len : pre_v.length = i := by
    have hl := (fwdPaths_props G hqw_mem).2.2.2.1
    simp [hprevdef, hl]
  -- Show `pre_v ++ γ_w ∈ ipath G (bInt k) r_b` and ends at `γ_in.getLastD r_b`, so `γ_in = pre_v ++ γ_w`!
  have hIw_sub : fwdSet G p_w r_w (T_k - i) ⊆ bInt G R θ a₀ x u k := by
    intro y hy
    have h1 := (fwdSet_subtree_iff G hfwd_k hpk_inc hqw_mem (by omega) hbnd.2.2.2).1
      (by rw [hqw_prev, hqw_last]; exact hy)
    obtain ⟨j, hjT, q2, hq2, _, rfl⟩ := h1
    unfold bInt; apply mem_union_right
    unfold fwdSet; rw [mem_biUnion]
    exact ⟨j, mem_range.2 hjT, mem_image.2 ⟨q2, hq2, rfl⟩⟩
  have hcat_ip : pre_v ++ γ_w ∈ ipath G (bInt G R θ a₀ x u k) r_b := by
    obtain ⟨hhw, hndw, hchw, hlenw, h1w, _⟩ := fwdPaths_props G hqw_mem
    obtain ⟨⟨hhγ, hndγ, hchγ⟩, hallγ⟩ := (mem_ipath G).1 hγ_w
    have hpre_ne : pre_v ≠ [] := by intro h; rw [h] at hpre_len; simp at hpre_len; omega
    have hpre_eq : q_w.tail = pre_v ++ [r_w] := by
      have hne_t : q_w.tail ≠ [] := by
        intro h; have := congrArg List.length h; simp [hlenw] at this
      have hlast_t : q_w.tail.getLast hne_t = r_w := by
        rw [← hqw_last, List.getLastD_eq_getLast?]
        revert hlenw hne_t
        cases q_w with
        | nil => intro h _; simp at h
        | cons a t =>
          intro _ hne_t
          simp only [List.tail_cons] at hne_t ⊢
          rw [List.getLast?_cons_of_ne_nil hne_t, List.getLast?_eq_some_getLast hne_t]; rfl
      rw [hprevdef, ← hlast_t, List.dropLast_append_getLast hne_t]
    have hpre_disj : ∀ a ∈ pre_v, ∀ b ∈ γ_w, a ≠ b := by
      intro a ha b hb heq; subst heq
      obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 ha
      have ha_F : pre_v[idx]'hidx = (q_w.take (idx + 2)).getLastD p_k := by
        have htl : (q_w.take (idx + 2)).length = idx + 2 := by
          simp [Nat.min_eq_left (by omega : idx + 2 ≤ q_w.length)]
        rw [getLastD_eq_getElem_of_len p_k htl, List.getElem_take]
        have h1 : pre_v[idx]'hidx = q_w.tail[idx]'(by simp [hlenw]; omega) := by
          dsimp only [pre_v]; rw [List.getElem_dropLast]
        rw [h1, List.getElem_tail]
      have hq_a := fwdPath_take G hqw_mem (j := idx) (by omega)
      have hb_Iw := hallγ _ hb
      have h1 := (fwdSet_subtree_iff G hfwd_k hpk_inc hqw_mem (by omega) hbnd.2.2.2).1
        (by rw [hqw_prev, hqw_last]; exact hb_Iw)
      obtain ⟨j, hjT, q2, hq2, hpref2, hq2last⟩ := h1
      have heq_q := hfwd_k.2.1 idx (by omega) j (by omega) _ hq_a q2 hq2 (ha_F.symm.trans hq2last.symm)
      have hl1 := (fwdPaths_props G hq_a).2.2.2.1
      have hl2 := hpref2.length_le
      rw [← heq_q, hl1, hlenw] at hl2; omega
    rw [mem_ipath]
    refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
    · cases hp : pre_v with
      | nil => exact absurd hp hpre_ne
      | cons a t =>
        have h0 : a = r_b := by
          have : q_w.tail.head? = some r_b := by
            rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by simp [hlenw]),
              List.getElem_tail, ← List.getElem?_eq_getElem (by omega : 1 < q_w.length)]
            exact h1w
          rw [hpre_eq, hp] at this; exact Option.some.inj (by simpa using this)
        simp [h0]
    · rw [List.nodup_append]
      exact ⟨(List.nodup_append.1 (hpre_eq ▸ hndw.tail)).1, hndγ, hpre_disj⟩
    · rw [List.isChain_append]
      refine ⟨(List.isChain_append.1 (hpre_eq ▸ hchw.tail)).1, hchγ, fun a ha b hb => ?_⟩
      have hb_eq : b = r_w := (Option.some.inj (hhγ.symm.trans (Option.mem_def.1 hb))).symm
      have ha_eq : a = p_w := by
        have hlen_t : q_w.tail.length = i + 1 := by simp [hlenw]
        have ha1 : a = pre_v[i - 1]'(by omega) := by
          have hlast : pre_v.getLastD r_b = a :=
            (Walks.getLastD_eq_iff hpre_ne).2 (Option.mem_def.1 ha)
          rw [← hlast, getLastD_eq_getElem_of_len (n := i - 1) r_b (by omega)]
        rw [ha1]
        have h1 : pre_v[i - 1]'(by omega) = q_w.tail[i - 1]'(by omega) := by
          dsimp only [pre_v]; rw [List.getElem_dropLast]
        rw [h1, List.getElem_tail, ← hqw_prev, List.getD_eq_getElem q_w p_k (by omega)]
        congr 1; omega
      rw [ha_eq, hb_eq]
      rw [← hqw_prev, ← hqw_last]; exact (fwdPaths_props G hqw_mem).2.2.2.2.2
    · intro y hy
      rcases List.mem_append.1 hy with hy | hy
      · obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hy
        have ha_F : pre_v[idx]'hidx = (q_w.take (idx + 2)).getLastD p_k := by
          have htl : (q_w.take (idx + 2)).length = idx + 2 := by
            simp [Nat.min_eq_left (by omega : idx + 2 ≤ q_w.length)]
          rw [getLastD_eq_getElem_of_len p_k htl, List.getElem_take]
          have h1 : pre_v[idx]'hidx = q_w.tail[idx]'(by simp [hlenw]; omega) := by
            dsimp only [pre_v]; rw [List.getElem_dropLast]
          rw [h1, List.getElem_tail]
        rw [ha_F]
        unfold bInt; apply mem_union_right
        unfold fwdSet; rw [mem_biUnion]
        exact ⟨idx, mem_range.2 (by omega), mem_image.2 ⟨_, fwdPath_take G hqw_mem (by omega), rfl⟩⟩
      · exact hIw_sub (hallγ y hy)
  have hcat_last : (pre_v ++ γ_w).getLastD r_b = γ_in.getLastD r_b := by
    have hne := ne_nil_of_mem_ipath G hγ_w
    rw [List.getLastD_eq_getLast?, List.getLast?_append_of_ne_nil _ hne,
      ← hlast, List.getLastD_eq_getLast?]
    cases h : γ_w.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.1 h) hne
    | some v => rfl
  have hγ_eq := hspec_b.tree.uniq γ_in hγ_in (pre_v ++ γ_w) hcat_ip hcat_last.symm
  have hne := ne_nil_of_mem_ipath G hγ_w
  refine ⟨by rw [hγ_eq, List.length_append, hpre_len]; have := List.length_pos_iff.2 hne; omega, ?_⟩
  rw [hγ_eq, List.drop_left' hpre_len]

end batchGeom

/-! ## Section 4: Regular forward cuts `regCut`, `tval = 1/d - fwdOcc`, and bias bounds -/

section regCuts

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Forward cut words at depth `j` from dart `p → v` (`overlap.md:20`). -/
def fwdCutWords (d : ℕ) (sl : Walks.SlotLabel G d) (p v : V) (j : ℕ) : Finset (Wd d) :=
  (SCLarge.fwdPaths G p v j).image (fun q => pword G d sl q.tail)

/-- Regular forward `d`-ary cut of exact depth `m` at `p → v` (`overlap.md:94`). -/
def regCut (d : ℕ) (sl : Walks.SlotLabel G d) (p v : V) (m : ℕ) : SCCutsPre.Cut V d where
  S := (range m).biUnion (fwdCutWords G d sl p v)
  P := fwdCutWords G d sl p v m
  lab := wlab G d sl v

lemma mem_fwdCutWords_iff {d : ℕ} (sl : Walks.SlotLabel G d) {p v : V} {j : ℕ} {γ : Wd d} :
    γ ∈ fwdCutWords G d sl p v j ↔
      ∃ q ∈ SCLarge.fwdPaths G p v j, pword G d sl q.tail = γ := by
  simp [fwdCutWords]

lemma fwdCutWords_len_and_lab {d : ℕ} (sl : Walks.SlotLabel G d) {p v : V} {j : ℕ}
    {q : List V} (hq : q ∈ SCLarge.fwdPaths G p v j) :
    (pword G d sl q.tail).length = j ∧ wlab G d sl v (pword G d sl q.tail) = q.getLastD p := by
  obtain ⟨_, _, hch, hlen, h1, _⟩ := fwdPaths_props G hq
  cases q with
  | nil => simp at hlen
  | cons a t =>
    cases t with
    | nil => simp at hlen
    | cons b t' =>
      have hb : b = v := Option.some.inj h1
      subst hb
      simp only [List.tail_cons]
      refine ⟨by rw [pword_length G d sl (List.cons_ne_nil _ _)]; simp only [List.length_cons] at hlen ⊢; omega, ?_⟩
      rw [wlab_pword G d sl rfl (List.isChain_cons_cons.1 hch).2,
        getLastD_congr_dflt (List.cons_ne_nil b t') b p]
      simp [List.getLastD_eq_getLast?, List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)]

/-- Structural properties of `regCut` inside a `chkFwd` tree (`IsCut`, `missing = 0`,
`relDepths = {m - |γ|}`, `IsBal 1`, `crit`, `p_y ∉ bdry`). -/
lemma regCut_props {d R m : ℕ} (hd : 2 ≤ d) (sl : Walks.SlotLabel G d) {O I : Finset V} {lam : V → ℝ}
    {y p_y : V} {D_y : ℕ} (hcrit : ∀ v, v ∉ O → lam v = lamc d)
    (ha : RegAnchor G d O R I y p_y D_y) (hm1 : 1 ≤ m) (hmD : m ≤ D_y) :
    let T := regCut G d sl p_y y m
    SCCutsPre.IsCut G d y (some p_y) T ∧
    (∀ γ ∈ T.S, SCCutsPre.missing d (some p_y) T γ = 0) ∧
    (∀ γ ∈ T.S, SCCutsPre.relDepths d (some p_y) T γ = {m - γ.length}) ∧
    SCCutsPre.IsBal d (some p_y) 1 T ∧
    (∀ γ ∈ T.S, lam (T.lab γ) = lamc d) ∧
    p_y ∉ SCCutsPre.bdry d T := by
  obtain ⟨_, _, _, hadj_py, p_anc, v_anc, T_anc, d_y, Inc, hadj_anc, hd_pos, hd_sum, hT_le,
    hp_inc, hchk, _, q_y, hq_y, hqy_last, hqy_prev, _, _, _⟩ := ha
  dsimp only
  set T := regCut G d sl p_y y m with hTdef
  have hmem_union : ∀ γ, γ ∈ T.S ∪ T.P ↔ ∃ j ≤ m, ∃ q ∈ SCLarge.fwdPaths G p_y y j,
      pword G d sl q.tail = γ := fun γ => by
    simp only [hTdef, regCut, mem_union, mem_biUnion, mem_range, mem_fwdCutWords_iff]
    constructor
    · rintro (⟨j, hj, q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
      · exact ⟨j, le_of_lt hj, q, hq, rfl⟩
      · exact ⟨m, le_rfl, q, hq, rfl⟩
    · rintro ⟨j, hj, q, hq, rfl⟩
      rcases hj.lt_or_eq with hlt | rfl
      · exact Or.inl ⟨j, hlt, q, hq, rfl⟩
      · exact Or.inr ⟨q, hq, rfl⟩
  have hcat_q : ∀ j ≤ m, ∀ q ∈ SCLarge.fwdPaths G p_y y j,
      q_y.dropLast ++ q.tail ∈ SCLarge.fwdPaths G p_anc v_anc (d_y + j) ∧
      (q_y.dropLast ++ q.tail).getLastD p_anc = q.getLastD p_y ∧
      (q_y.dropLast ++ q.tail).getD (d_y + j) p_anc = q.getD j p_y := fun j hj q hq => by
    have h := fwdPaths_concat G hchk hp_inc hq_y (j := j) (by omega) (by rwa [hqy_prev, hqy_last])
    rwa [hqy_prev] at h
  have hlab_inj : ∀ j₁ ≤ m, ∀ j₂ ≤ m, ∀ q₁ ∈ SCLarge.fwdPaths G p_y y j₁,
      ∀ q₂ ∈ SCLarge.fwdPaths G p_y y j₂, q₁.getLastD p_y = q₂.getLastD p_y → q₁ = q₂ := by
    intro j₁ hj1 j₂ hj2 q₁ hq1 q₂ hq2 hlast
    have hc1 := hcat_q j₁ hj1 q₁ hq1
    have hc2 := hcat_q j₂ hj2 q₂ hq2
    have heq := hchk.2.1 (d_y + j₁) (by omega) (d_y + j₂) (by omega) _ hc1.1 _ hc2.1
      (hc1.2.1.trans (hlast.trans hc2.2.1.symm))
    have htail : q₁.tail = q₂.tail := List.append_cancel_left heq
    have hh1 := (fwdPaths_props G hq1).1
    have hh2 := (fwdPaths_props G hq2).1
    cases q₁ <;> cases q₂ <;> simp at hh1 hh2 htail
    rw [hh1, hh2, htail]
  have hcut : SCCutsPre.IsCut G d y (some p_y) T := by
    refine
      { root_mem := by
          simp only [hTdef, regCut, mem_biUnion, mem_range, mem_fwdCutWords_iff]
          exact ⟨0, by omega, [p_y, y], fwdPaths_zero_mem G hadj_py, rfl⟩
        root_lab := rfl
        disj := Finset.disjoint_left.2 fun γ hS hP => by
          simp only [hTdef, regCut, mem_biUnion, mem_range, mem_fwdCutWords_iff] at hS hP
          obtain ⟨j, hj, q1, hq1, rfl⟩ := hS
          obtain ⟨q2, hq2, heq⟩ := hP
          have h1 := (fwdCutWords_len_and_lab G sl hq1).1
          have h2 := (fwdCutWords_len_and_lab G sl hq2).1
          rw [heq] at h2; omega
        par_mem := fun γ hγ hne => by
          obtain ⟨j, hj, q, hq, rfl⟩ := (hmem_union γ).1 hγ
          have hj1 : 1 ≤ j := by
            by_contra h0; have : j = 0 := by omega
            subst this; rw [fwdPaths_zero_eq G hq] at hne; exact hne rfl
          obtain ⟨hdl, _⟩ := fwdPath_dropLast G (r := j - 1) (by rwa [Nat.sub_add_cancel hj1])
          have htail_len : 2 ≤ q.tail.length := by
            have := (fwdPaths_props G hq).2.2.2.1; simp [this]; omega
          have hdl_tail : q.dropLast.tail = q.tail.dropLast := by
            cases q with
            | nil => simp at htail_len
            | cons a t =>
              cases t with
              | nil => simp at htail_len
              | cons b t' => rfl
          simp only [hTdef, regCut, mem_biUnion, mem_range, mem_fwdCutWords_iff]
          exact ⟨j - 1, by omega, q.dropLast, hdl, by rw [hdl_tail, pword_dropLast G d sl htail_len]⟩
        adj := fun γ hγ hne => by
          obtain ⟨j, hj, q, hq, rfl⟩ := (hmem_union γ).1 hγ
          have hj1 : 1 ≤ j := by
            by_contra h0; have : j = 0 := by omega
            subst this; rw [fwdPaths_zero_eq G hq] at hne; exact hne rfl
          obtain ⟨hdl, hdl_last⟩ := fwdPath_dropLast G (r := j - 1) (by rwa [Nat.sub_add_cancel hj1])
          have htail_len : 2 ≤ q.tail.length := by
            have := (fwdPaths_props G hq).2.2.2.1; simp [this]; omega
          have hdl_tail : q.dropLast.tail = q.tail.dropLast := by
            cases q with
            | nil => simp at htail_len
            | cons a t =>
              cases t with
              | nil => simp at htail_len
              | cons b t' => rfl
          change G.Adj (wlab G d sl y (pword G d sl q.tail).dropLast)
            (wlab G d sl y (pword G d sl q.tail))
          rw [← pword_dropLast G d sl htail_len, ← hdl_tail,
            (fwdCutWords_len_and_lab G sl hdl).2, (fwdCutWords_len_and_lab G sl hq).2,
            hdl_last, Nat.sub_add_cancel hj1]
          exact (fwdPaths_props G hq).2.2.2.2.2
        inj := fun γ₁ h₁ γ₂ h₂ hlab => by
          simp only [Finset.mem_coe, hTdef, regCut, mem_biUnion, mem_range, mem_fwdCutWords_iff] at h₁ h₂
          obtain ⟨j₁, hj1, q₁, hq1, rfl⟩ := h₁
          obtain ⟨j₂, hj2, q₂, hq2, rfl⟩ := h₂
          change wlab G d sl y (pword G d sl q₁.tail) = wlab G d sl y (pword G d sl q₂.tail) at hlab
          rw [(fwdCutWords_len_and_lab G sl hq1).2, (fwdCutWords_len_and_lab G sl hq2).2] at hlab
          rw [hlab_inj j₁ (le_of_lt hj1) j₂ (le_of_lt hj2) q₁ hq1 q₂ hq2 hlab]
        bdry_out := fun γ hP γ' hS hlab => by
          simp only [hTdef, regCut, mem_biUnion, mem_range, mem_fwdCutWords_iff] at hP hS
          obtain ⟨q₁, hq1, rfl⟩ := hP
          obtain ⟨j₂, hj2, q₂, hq2, rfl⟩ := hS
          change wlab G d sl y (pword G d sl q₁.tail) = wlab G d sl y (pword G d sl q₂.tail) at hlab
          rw [(fwdCutWords_len_and_lab G sl hq1).2, (fwdCutWords_len_and_lab G sl hq2).2] at hlab
          have heq := hlab_inj m le_rfl j₂ (le_of_lt hj2) q₁ hq1 q₂ hq2 hlab
          have h1 := (fwdPaths_props G hq1).2.2.2.1
          have h2 := (fwdPaths_props G hq2).2.2.2.1
          rw [heq] at h1; omega
        kids_inj := fun γ i j hi hj hlab => by
          obtain ⟨k₁, hk1, q₁, hq1, heq1⟩ := (hmem_union _).1 hi
          obtain ⟨k₂, hk2, q₂, hq2, heq2⟩ := (hmem_union _).1 hj
          change wlab G d sl y (γ ++ [i]) = wlab G d sl y (γ ++ [j]) at hlab
          rw [← heq1, ← heq2, (fwdCutWords_len_and_lab G sl hq1).2,
            (fwdCutWords_len_and_lab G sl hq2).2] at hlab
          have heq := hlab_inj k₁ hk1 k₂ hk2 q₁ hq1 q₂ hq2 hlab
          rw [heq] at heq1
          have h1 := heq1.symm.trans heq2
          simpa using h1
        complete := fun γ hγ z hadj_z => by
          simp only [hTdef, regCut, mem_biUnion, mem_range, mem_fwdCutWords_iff] at hγ
          obtain ⟨j, hj, q, hq, rfl⟩ := hγ
          change G.Adj (wlab G d sl y (pword G d sl q.tail)) z at hadj_z
          rw [(fwdCutWords_len_and_lab G sl hq).2] at hadj_z
          by_cases hz_prev : z = q.getD j p_y
          · cases j with
            | zero =>
              rw [fwdPaths_zero_eq G hq] at hz_prev ⊢
              right; left; exact ⟨rfl, by simpa using hz_prev.symm⟩
            | succ j1 =>
              left
              obtain ⟨hdl, hdl_last⟩ := fwdPath_dropLast G hq
              have htail_len : 2 ≤ q.tail.length := by
                have := (fwdPaths_props G hq).2.2.2.1; simp [this]
              have hdl_tail : q.dropLast.tail = q.tail.dropLast := by
                cases q with
                | nil => simp at htail_len
                | cons a t =>
                  cases t with
                  | nil => simp at htail_len
                  | cons b t' => rfl
              refine ⟨by intro h; have := (fwdCutWords_len_and_lab G sl hq).1; rw [h] at this; simp at this, ?_⟩
              change z = wlab G d sl y (pword G d sl q.tail).dropLast
              rw [← pword_dropLast G d sl htail_len, ← hdl_tail,
                (fwdCutWords_len_and_lab G sl hdl).2, hdl_last, hz_prev]
          · right; right
            have hcat := hcat_q j (le_of_lt hj) q hq
            have hzkids : z ∈ kidsF G ((q_y.dropLast ++ q.tail).getD (d_y + j) p_anc)
                ((q_y.dropLast ++ q.tail).getLastD p_anc) := by
              unfold kidsF; rw [hcat.2.2, hcat.2.1, mem_erase, SimpleGraph.mem_neighborFinset]
              exact ⟨hz_prev, hadj_z⟩
            have hext_full := fwdPath_extend G hchk hp_inc hcat.1 (by omega) hzkids
            have hsplit := fwdPaths_split G (i := d_y) (j := j + 1)
              (by simpa [Nat.add_assoc] using hext_full)
            have hlen_qy := (fwdPaths_props G hq_y).2.2.2.1
            have htake : ((q_y.dropLast ++ q.tail) ++ [z]).take (d_y + 2) = q_y := by
              have h1 := (fwdPaths_props G hcat.1).2.2.2.1
              rw [List.take_append_of_le_length (by omega)]
              have hq_len := (fwdPaths_props G hq).2.2.2.1
              have hq_1 := (fwdPaths_props G hq).2.2.2.2.1
              have hqy_ne : q_y ≠ [] := by intro h; rw [h] at hlen_qy; simp at hlen_qy
              cases q with
              | nil => simp at hq_len
              | cons a t =>
                cases t with
                | nil => simp at hq_len
                | cons b t' =>
                  have hb_eq : b = y := Option.some.inj hq_1
                  rcases hb_eq.symm with rfl
                  have hqy_eq : q_y.dropLast ++ [y] = q_y := by
                    have : y = q_y.getLast hqy_ne := by
                      rw [← hqy_last, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hqy_ne]; rfl
                    rw [this, List.dropLast_append_getLast hqy_ne]
                  simp only [List.tail_cons]
                  have : q_y.dropLast ++ (y :: t') = q_y ++ t' := by rw [← hqy_eq]; simp
                  rw [this, List.take_left' hlen_qy]
            dsimp only at hsplit
            rw [← List.append_assoc, htake, hqy_prev, hqy_last] at hsplit
            have hdrop_eq : ((q_y.dropLast ++ q.tail) ++ [z]).drop d_y = q ++ [z] := by
              have hq_len := (fwdPaths_props G hq).2.2.2.1
              have hq_hd := (fwdPaths_props G hq).1
              have h1 : q_y.dropLast.length = d_y + 1 := by simp [hlen_qy]
              rw [List.append_assoc, List.drop_append_of_le_length (by omega : d_y ≤ q_y.dropLast.length)]
              have hdl_drop : q_y.dropLast.drop d_y = [p_y] := by
                apply List.ext_getElem
                · simp [h1]
                · intro idx hi1 hi2
                  have hidx0 : idx = 0 := by simp at hi2; omega
                  subst hidx0
                  simp only [List.getElem_drop, add_zero]
                  rw [List.getElem_dropLast (by omega), ← hqy_prev,
                    List.getD_eq_getElem q_y p_anc (by omega)]
                  rfl
              rw [hdl_drop]
              cases q with
              | nil => simp at hq_len
              | cons a t =>
                have ha_eq : a = p_y := Option.some.inj hq_hd
                rcases ha_eq.symm with rfl; simp
            rw [hdrop_eq] at hsplit
            have hq_t_ne : q.tail ≠ [] := by
              have hl := (fwdPaths_props G hq).2.2.2.1
              cases q with
              | nil => simp at hl
              | cons a t =>
                cases t with
                | nil => simp at hl
                | cons b t' => simp
            have hq_t_last : q.tail.getLastD y = q.getLastD p_y := by
              cases q with
              | nil => exact absurd rfl hq_t_ne
              | cons a t =>
                simp only [List.tail_cons] at hq_t_ne ⊢
                rw [List.getLastD_eq_getLast?, List.getLastD_eq_getLast?,
                  List.getLast?_cons_of_ne_nil hq_t_ne]
                cases h : t.getLast? with
                | none => exact absurd (List.getLast?_eq_none_iff.1 h) hq_t_ne
                | some w => rfl
            have htail_ext : (q ++ [z]).tail = q.tail ++ [z] := by
              cases q with
              | nil => simp at hq_t_ne
              | cons a t => rfl
            refine ⟨sl.slot (q.getLastD p_y) z, (hmem_union _).2 ⟨j + 1, by omega, q ++ [z], hsplit.1, ?_⟩, ?_⟩
            · rw [htail_ext, pword_append_singleton G d sl hq_t_ne y z, hq_t_last]
            · change wlab G d sl y (pword G d sl q.tail ++ [sl.slot (q.getLastD p_y) z]) = z
              rw [wlab_append, (fwdCutWords_len_and_lab G sl hq).2, wlab_cons,
                slotStep_slot G d sl hadj_z, wlab_nil]
        no_back := fun γ i hi => by
          obtain ⟨j, hj, q, hq, heq⟩ := (hmem_union _).1 hi
          have hj1 : 1 ≤ j := by
            have hl := (fwdCutWords_len_and_lab G sl hq).1
            rw [heq] at hl; simp at hl; omega
          have hq_len := (fwdPaths_props G hq).2.2.2.1
          have hq_nd := (fwdPaths_props G hq).2.1
          have hlab_i : T.lab (γ ++ [i]) = q.getLastD p_y := by
            change wlab G d sl y (γ ++ [i]) = _; rw [← heq, (fwdCutWords_len_and_lab G sl hq).2]
          refine ⟨fun hγ_ne => ?_, fun hγ_nil => ?_⟩
          · -- `γ ≠ []` (`j ≥ 2`): `q[j+1] ≠ q[j-1]` by `q.Nodup`!
            have hj2 : 2 ≤ j := by
              have hl := (fwdCutWords_len_and_lab G sl hq).1
              rw [heq] at hl; simp at hl
              have := List.length_pos_iff.2 hγ_ne; omega
            obtain ⟨hdl1, hdl1_last⟩ := fwdPath_dropLast G (r := j - 1) (by rwa [Nat.sub_add_cancel hj1])
            obtain ⟨hdl2, hdl2_last⟩ := fwdPath_dropLast G (r := j - 2) (by
              have : j - 1 = j - 2 + 1 := by omega
              rw [← this]; exact hdl1)
            have hdl_len : q.dropLast.length = j + 1 := by simp [hq_len]
            have htail_len1 : 2 ≤ q.tail.length := by simp [hq_len]; omega
            have htail_len2 : 2 ≤ q.dropLast.tail.length := by simp [hq_len]; omega
            have hdl_tail1 : q.dropLast.tail = q.tail.dropLast := by
              cases q with
              | nil => simp at hq_len
              | cons a t => cases t with | nil => simp at hq_len | cons b t' => rfl
            have hdl_tail2 : q.dropLast.dropLast.tail = q.dropLast.tail.dropLast := by
              have hlen_dl : 2 ≤ q.dropLast.length := by omega
              cases hqdl : q.dropLast with
              | nil => rw [hqdl] at hlen_dl; simp at hlen_dl
              | cons a t =>
                cases t with
                | nil => rw [hqdl] at hlen_dl; simp at hlen_dl
                | cons b t' => rfl
            have hγ_eq : pword G d sl q.dropLast.tail = γ := by
              rw [hdl_tail1, pword_dropLast G d sl htail_len1, heq, List.dropLast_concat]
            have hγdl_eq : pword G d sl q.dropLast.dropLast.tail = γ.dropLast := by
              rw [hdl_tail2, pword_dropLast G d sl htail_len2, hγ_eq]
            have hlab_dl : T.lab γ.dropLast = q[j - 1]'(by omega) := by
              change wlab G d sl y γ.dropLast = _
              rw [← hγdl_eq, (fwdCutWords_len_and_lab G sl hdl2).2, hdl2_last,
                List.getD_eq_getElem _ _ (by omega : j - 2 + 1 < q.dropLast.length),
                List.getElem_dropLast (by omega)]
              congr 1; omega
            rw [hlab_i, getLastD_eq_getElem_of_len p_y hq_len, hlab_dl]
            intro heq_v
            have hinj := (List.nodup_iff_injective_getElem.1 hq_nd)
              (a₁ := ⟨j + 1, by omega⟩) (a₂ := ⟨j - 1, by omega⟩) heq_v
            have : j + 1 = j - 1 := congrArg Fin.val hinj
            omega
          · subst hγ_nil
            intro hopt
            have heq_p : T.lab [i] = p_y := (Option.some.inj hopt).symm
            simp only [List.nil_append] at hlab_i
            rw [hlab_i, getLastD_eq_getElem_of_len p_y hq_len] at heq_p
            have hq0 : q[0]'(by omega) = p_y := by
              have hh := (fwdPaths_props G hq).1
              rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < q.length)] at hh
              exact Option.some.inj hh
            have hinj := (List.nodup_iff_injective_getElem.1 hq_nd)
              (a₁ := ⟨j + 1, by omega⟩) (a₂ := ⟨0, by omega⟩) (heq_p.trans hq0.symm)
            simp at hinj
        pre_out := fun a ha γ hγ heq => by
          rcases (Option.some.inj ha) with rfl
          simp only [hTdef, regCut, mem_biUnion, mem_range, mem_fwdCutWords_iff] at hγ
          obtain ⟨j, _, q, hq, rfl⟩ := hγ
          change wlab G d sl y (pword G d sl q.tail) = p_y at heq
          rw [(fwdCutWords_len_and_lab G sl hq).2] at heq
          obtain ⟨hh, hnd, _, hlen, _, _⟩ := fwdPaths_props G hq
          have hq0 : q[0]'(by omega) = p_y := by
            rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < q.length)] at hh
            exact Option.some.inj hh
          have hql : q[j + 1]'(by omega) = p_y := by rwa [← getLastD_eq_getElem_of_len p_y hlen]
          have hinj := (List.nodup_iff_injective_getElem.1 hnd)
            (a₁ := ⟨j + 1, by omega⟩) (a₂ := ⟨0, by omega⟩) (hql.trans hq0.symm)
          simp at hinj }
  have hmiss : ∀ γ ∈ T.S, SCCutsPre.missing d (some p_y) T γ = 0 := by
    intro γ hγ
    simp only [hTdef, regCut, mem_biUnion, mem_range, mem_fwdCutWords_iff] at hγ
    obtain ⟨j, hj, q, hq, rfl⟩ := hγ
    have hcat := hcat_q j (le_of_lt hj) q hq
    have hdeg_v : G.degree (q.getLastD p_y) = d + 1 := by
      have := hchk.1 (d_y + j) (by omega) _ hcat.1
      rwa [hcat.2.1] at this
    have hlab_eq : T.lab (pword G d sl q.tail) = q.getLastD p_y :=
      (fwdCutWords_len_and_lab G sl hq).2
    -- Map `kidsF G (q.getD j p_y) (q.getLastD p_y)` (card `d`) injectively into `{i | γ ++ [i] ∈ T.S ∪ T.P}`.
    have hkids_card : (kidsF G (q.getD j p_y) (q.getLastD p_y)).card = d := by
      unfold kidsF
      rw [card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).2 (fwdPaths_props G hq).2.2.2.2.2.symm),
        SimpleGraph.card_neighborFinset_eq_degree, hdeg_v]
      omega
    have hge_d : d ≤ SCCutsPre.kidCount d T (pword G d sl q.tail) := by
      calc d = (kidsF G (q.getD j p_y) (q.getLastD p_y)).card := hkids_card.symm
        _ ≤ SCCutsPre.kidCount d T (pword G d sl q.tail) := by
          refine Finset.card_le_card_of_injOn (fun z => sl.slot (q.getLastD p_y) z) ?_ ?_
          · intro z hz
            have hadj_z : G.Adj (T.lab (pword G d sl q.tail)) z := by
              rw [hlab_eq]; exact (SimpleGraph.mem_neighborFinset G _ _).1 (mem_erase.1 hz).2
            have hz_ne : z ≠ q.getD j p_y := (mem_erase.1 hz).1
            rcases hcut.complete (pword G d sl q.tail) (by
              simp only [hTdef, regCut, mem_biUnion, mem_range, mem_fwdCutWords_iff]
              exact ⟨j, hj, q, hq, rfl⟩) z hadj_z with ⟨hne, hpar⟩ | ⟨hnil, hpre⟩ | ⟨i, hi, hlabi⟩
            · exfalso
              cases j with
              | zero => rw [fwdPaths_zero_eq G hq] at hne; exact hne rfl
              | succ j1 =>
                obtain ⟨hdl, hdl_last⟩ := fwdPath_dropLast G hq
                have htail_len : 2 ≤ q.tail.length := by
                  have := (fwdPaths_props G hq).2.2.2.1; simp [this]
                have hdl_tail : q.dropLast.tail = q.tail.dropLast := by
                  cases q with
                  | nil => simp at htail_len
                  | cons a t => cases t with | nil => simp at htail_len | cons b t' => rfl
                change z = wlab G d sl y (pword G d sl q.tail).dropLast at hpar
                rw [← pword_dropLast G d sl htail_len, ← hdl_tail,
                  (fwdCutWords_len_and_lab G sl hdl).2, hdl_last] at hpar
                exact hz_ne hpar
            · exfalso
              have hj0 : j = 0 := by
                have := (fwdCutWords_len_and_lab G sl hq).1; rw [hnil] at this; exact this.symm
              subst hj0; rw [fwdPaths_zero_eq G hq] at hz_ne
              exact hz_ne (Option.some.inj hpre).symm
            · have hi_eq : i = sl.slot (q.getLastD p_y) z := by
                have h1 : G.Adj (q.getLastD p_y) z := by rwa [← hlab_eq]
                have h2 : T.lab (pword G d sl q.tail ++ [i]) = slotStep G d sl (q.getLastD p_y) i := by
                  change wlab G d sl y (pword G d sl q.tail ++ [i]) = _
                  rw [wlab_append, (fwdCutWords_len_and_lab G sl hq).2, wlab_cons, wlab_nil]
                have hslot : slotStep G d sl (q.getLastD p_y) i = z := h2.symm.trans hlabi
                unfold slotStep at hslot
                split_ifs at hslot with hex
                · have hspec := Classical.choose_spec hex
                  rw [hslot] at hspec; exact hspec.2.symm
                · exact absurd hslot (G.ne_of_adj h1)
              dsimp only
              rw [← hi_eq]
              exact mem_filter.2 ⟨mem_univ _, hi⟩
          · intro z₁ hz₁ z₂ hz₂ hslot_eq
            exact sl.inj ((SimpleGraph.mem_neighborFinset G _ _).1 (mem_erase.1 hz₁).2)
              ((SimpleGraph.mem_neighborFinset G _ _).1 (mem_erase.1 hz₂).2) hslot_eq
    unfold SCCutsPre.missing SCCutsPre.slotCount
    simp only [reduceCtorEq, and_false, ↓reduceIte]
    omega
  have hrel : ∀ γ ∈ T.S, SCCutsPre.relDepths d (some p_y) T γ = {m - γ.length} := by
    intro γ hγ
    have hP_len : ∀ δ ∈ T.P, δ.length = m := fun δ hδ => by
      obtain ⟨q, hq, rfl⟩ := (mem_fwdCutWords_iff G sl).1 hδ
      exact (fwdCutWords_len_and_lab G sl hq).1
    have hS_no_miss : T.S.filter (fun δ => γ <+: δ ∧ 0 < SCCutsPre.missing d (some p_y) T δ) = ∅ := by
      ext δ; simp only [mem_filter, notMem_empty, iff_false, not_and]
      intro hδ _; rw [hmiss δ hδ]; omega
    -- Show there exists at least one `δ ∈ T.P` extending `γ` (by induction on `m - γ.length`).
    have hex_leaf : ∀ n : ℕ, ∀ γ' ∈ T.S, m - γ'.length = n → ∃ δ ∈ T.P, γ' <+: δ := by
      intro n
      induction n with
      | zero =>
        intro γ' hγ' h0
        simp only [hTdef, regCut, mem_biUnion, mem_range, mem_fwdCutWords_iff] at hγ'
        obtain ⟨j, hj, q, hq, rfl⟩ := hγ'
        have := (fwdCutWords_len_and_lab G sl hq).1; omega
      | succ n' ih =>
        intro γ' hγ' hlen
        -- Since `missing = 0`, `kidCount ≥ d ≥ 1`, so some child `γ' ++ [i] ∈ T.S ∪ T.P`.
        have hkc : 1 ≤ SCCutsPre.kidCount d T γ' := by
          have hm0 := hmiss γ' hγ'
          unfold SCCutsPre.missing SCCutsPre.slotCount at hm0
          simp only [reduceCtorEq, and_false, ↓reduceIte] at hm0
          omega
        unfold SCCutsPre.kidCount at hkc
        obtain ⟨i, hi⟩ := Finset.card_pos.1 (by omega : 0 < (univ.filter (fun i : Fin (d + 1) => γ' ++ [i] ∈ T.S ∪ T.P)).card)
        have hi' := (mem_filter.1 hi).2
        rcases mem_union.1 hi' with hS' | hP'
        · obtain ⟨δ, hδP, hpref⟩ := ih (γ' ++ [i]) hS' (by simp; omega)
          exact ⟨δ, hδP, (List.prefix_append _ _).trans hpref⟩
        · exact ⟨γ' ++ [i], hP', List.prefix_append _ _⟩
    unfold SCCutsPre.relDepths
    rw [hS_no_miss, image_empty, union_empty]
    ext k
    simp only [mem_image, mem_filter, mem_singleton]
    constructor
    · rintro ⟨δ, ⟨hδP, _⟩, rfl⟩; rw [hP_len δ hδP]
    · rintro rfl
      obtain ⟨δ, hδP, hpref⟩ := hex_leaf (m - γ.length) γ hγ rfl
      exact ⟨δ, ⟨hδP, hpref⟩, by rw [hP_len δ hδP]⟩
  refine ⟨hcut, hmiss, hrel, fun v hv a ha b hb => ?_, fun γ hγ => ?_, ?_⟩
  · rw [hrel v hv, mem_singleton] at ha hb; omega
  · simp only [hTdef, regCut, mem_biUnion, mem_range, mem_fwdCutWords_iff] at hγ
    obtain ⟨j, hj, q, hq, rfl⟩ := hγ
    change lam (wlab G d sl y (pword G d sl q.tail)) = lamc d
    rw [(fwdCutWords_len_and_lab G sl hq).2]
    have hcat := hcat_q j (le_of_lt hj) q hq
    have hnotO := (hchk.2.2 (d_y + j) (by omega) (by omega) _ hcat.1).1
    rw [hcat.2.1] at hnotO
    exact hcrit _ hnotO
  · intro hp_bdry
    unfold SCCutsPre.bdry at hp_bdry; rw [mem_image] at hp_bdry
    obtain ⟨γ, hγP, hlab⟩ := hp_bdry
    obtain ⟨q, hq, rfl⟩ := (mem_fwdCutWords_iff G sl).1 hγP
    change wlab G d sl y (pword G d sl q.tail) = p_y at hlab
    rw [(fwdCutWords_len_and_lab G sl hq).2] at hlab
    obtain ⟨hh, hnd, _, hlen, _, _⟩ := fwdPaths_props G hq
    have hq0 : q[0]'(by omega) = p_y := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega : 0 < q.length)] at hh
      exact Option.some.inj hh
    have hql : q[m + 1]'(by omega) = p_y := by rwa [← getLastD_eq_getElem_of_len p_y hlen]
    have hinj := (List.nodup_iff_injective_getElem.1 hnd)
      (a₁ := ⟨m + 1, by omega⟩) (a₂ := ⟨0, by omega⟩) (hql.trans hq0.symm)
    simp at hinj

/-! ### 4.1 `bPlus` monotonicity and bias bound from `hP6` + `hP7` -/

lemma bPlus_nonneg_and_mono {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (O : Finset V) {a z : V} (haz : G.Adj a z) :
    (∀ J : ℕ, 0 ≤ SCCutsPre.bPlus G d O a z J) ∧
    ∀ J₁ J₂ : ℕ, J₁ ≤ J₂ → SCCutsPre.bPlus G d O a z J₁ ≤ SCCutsPre.bPlus G d O a z J₂ := by
  let S : ℕ → Finset (List V) := fun k =>
    (Walks.pfrom G z).filter (fun l => l.length = k + 1 ∧ a ∉ l ∧ ∀ v ∈ l.tail, v ∉ O)
  let prevV : List V → V := fun p => if p.length = 1 then a else p.dropLast.getLastD z
  have hstep : ∀ k, (S (k + 1)).card ≤ d * (S k).card := by
    intro k
    let T := (S k).sigma (fun p => (G.neighborFinset (p.getLastD z)).erase (prevV p))
    have hinj : ∀ l ∈ S (k + 1), (⟨l.dropLast, l.getLastD z⟩ : Σ _ : List V, V) ∈ T := by
      intro l hl
      simp only [S, mem_filter, Walks.mem_pfrom] at hl
      obtain ⟨⟨hh, hnd, hch⟩, hlen, ha, hO⟩ := hl
      have hl_ne : l ≠ [] := by intro h; rw [h] at hlen; simp at hlen
      have hdl_ne : l.dropLast ≠ [] := by
        intro h; have := congrArg List.length h; simp [hlen] at this
      have hsplit : l.dropLast ++ [l.getLastD z] = l := by
        have : l.getLastD z = l.getLast hl_ne := by
          rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hl_ne]; rfl
        rw [this, List.dropLast_append_getLast hl_ne]
      have hdl_mem : l.dropLast ∈ S k := by
        simp only [S, mem_filter, Walks.mem_pfrom]
        refine ⟨⟨?_, (List.nodup_append.1 (hsplit ▸ hnd)).1,
          (List.isChain_append.1 (hsplit ▸ hch)).1⟩, by simp [hlen],
          fun h => ha (List.dropLast_subset l h), fun v hv => hO v ?_⟩
        · cases l with
          | nil => simp at hlen
          | cons x1 t =>
            cases t with
            | nil => simp at hlen
            | cons x2 t' => simpa using hh
        · cases l with
          | nil => simp at hlen
          | cons x1 t =>
            cases t with
            | nil => simp at hlen
            | cons x2 t' =>
              have : (x1 :: x2 :: t').dropLast = x1 :: (x2 :: t').dropLast := rfl
              rw [this] at hv; exact List.dropLast_subset _ hv
      refine mem_sigma.2 ⟨hdl_mem, mem_erase.2 ⟨?_, (SimpleGraph.mem_neighborFinset G _ _).2 ?_⟩⟩
      · unfold prevV
        by_cases hk0 : k = 0
        · subst hk0
          have h1 : l.dropLast.length = 1 := by simp [hlen]
          rw [if_pos h1]
          intro heq; dsimp only at heq
          exact ha (heq ▸ List.mem_of_getLast? ((Walks.getLastD_eq_iff hl_ne).1 rfl))
        · have h1 : l.dropLast.length ≠ 1 := by simp [hlen]; omega
          rw [if_neg h1]
          intro heq; dsimp only at heq
          have hdl2_ne : l.dropLast.dropLast ≠ [] := by
            intro h; have := congrArg List.length h; simp [hlen] at this; omega
          have hmem_dl : l.getLastD z ∈ l.dropLast :=
            heq.symm ▸ List.dropLast_subset _ (getLastD_mem hdl2_ne z)
          rw [← hsplit, List.nodup_append] at hnd
          exact hnd.2.2 _ hmem_dl _ (List.mem_singleton_self _) rfl
      · rw [← hsplit, List.isChain_append] at hch
        exact hch.2.2 (l.dropLast.getLastD z) ((Walks.getLastD_eq_iff hdl_ne).1 rfl) (l.getLastD z) rfl
    have hcard_le : (S (k + 1)).card ≤ T.card := by
      refine Finset.card_le_card_of_injOn (fun l => ⟨l.dropLast, l.getLastD z⟩) hinj ?_
      intro l₁ hl₁ l₂ hl₂ heq
      have h1 : l₁ ≠ [] := by
        have := (mem_filter.1 hl₁).2.1; intro h; rw [h] at this; simp at this
      have h2 : l₂ ≠ [] := by
        have := (mem_filter.1 hl₂).2.1; intro h; rw [h] at this; simp at this
      have hs1 : l₁.dropLast ++ [l₁.getLastD z] = l₁ := by
        have : l₁.getLastD z = l₁.getLast h1 := by
          rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast h1]; rfl
        rw [this, List.dropLast_append_getLast h1]
      have hs2 : l₂.dropLast ++ [l₂.getLastD z] = l₂ := by
        have : l₂.getLastD z = l₂.getLast h2 := by
          rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast h2]; rfl
        rw [this, List.dropLast_append_getLast h2]
      have hfst : l₁.dropLast = l₂.dropLast := congrArg Sigma.fst heq
      have hsnd : l₁.getLastD z = l₂.getLastD z := by
        simpa [hfst] using heq
      rw [← hs1, ← hs2, hfst, hsnd]
    have hT_le : T.card ≤ d * (S k).card := by
      rw [Finset.card_sigma]
      have hfib : ∀ p ∈ S k, ((G.neighborFinset (p.getLastD z)).erase (prevV p)).card ≤ d := by
        intro p hp
        have hadj_p : G.Adj (p.getLastD z) (prevV p) := by
          simp only [S, mem_filter, Walks.mem_pfrom] at hp
          obtain ⟨⟨hh, _, hch⟩, hlen, _⟩ := hp
          unfold prevV
          by_cases hk0 : k = 0
          · subst hk0
            rcases p with _ | ⟨x1, _ | ⟨x2, t⟩⟩ <;> simp at hh hlen
            subst hh; simpa using haz.symm
          · have h1 : p.length ≠ 1 := by omega
            rw [if_neg h1]
            have hpne : p ≠ [] := by intro h; rw [h] at hlen; simp at hlen
            have hpdl_ne : p.dropLast ≠ [] := by
              intro h; have := congrArg List.length h; simp [hlen] at this; omega
            have hsp : p.dropLast ++ [p.getLastD z] = p := by
              have : p.getLastD z = p.getLast hpne := by
                rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hpne]; rfl
              rw [this, List.dropLast_append_getLast hpne]
            rw [← hsp, List.isChain_append] at hch
            exact (hch.2.2 _ ((Walks.getLastD_eq_iff hpdl_ne).1 rfl) _ rfl).symm
        rw [card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).2 hadj_p),
          SimpleGraph.card_neighborFinset_eq_degree]
        have := hdeg (p.getLastD z); omega
      calc ∑ p ∈ S k, ((G.neighborFinset (p.getLastD z)).erase (prevV p)).card
          ≤ ∑ _p ∈ S k, d := sum_le_sum hfib
        _ = d * (S k).card := by simp [mul_comm]
    exact hcard_le.trans hT_le
  have hS0 : (S 0).card ≤ 1 := by
    refine Finset.card_le_one.2 fun l₁ hl₁ l₂ hl₂ => ?_
    simp only [S, mem_filter, Walks.mem_pfrom] at hl₁ hl₂
    rcases l₁ with _ | ⟨a1, _ | ⟨b1, t1⟩⟩ <;> rcases l₂ with _ | ⟨a2, _ | ⟨b2, t2⟩⟩ <;>
      simp at hl₁ hl₂
    rw [hl₁.1, hl₂.1]
  have hratio_step : ∀ k, ((S (k + 1)).card : ℝ) * ((d : ℝ)⁻¹) ^ (k + 1) ≤
      ((S k).card : ℝ) * ((d : ℝ)⁻¹) ^ k := fun k => by
    have hdpos : (0 : ℝ) < d := by positivity
    have h1 : ((S (k + 1)).card : ℝ) ≤ (d : ℝ) * ((S k).card : ℝ) := by exact_mod_cast hstep k
    calc ((S (k + 1)).card : ℝ) * ((d : ℝ)⁻¹) ^ (k + 1)
        ≤ ((d : ℝ) * ((S k).card : ℝ)) * ((d : ℝ)⁻¹ * ((d : ℝ)⁻¹) ^ k) := by
          rw [pow_succ']; exact mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ((d : ℝ) * (d : ℝ)⁻¹) * (((S k).card : ℝ) * ((d : ℝ)⁻¹) ^ k) := by ring
      _ = ((S k).card : ℝ) * ((d : ℝ)⁻¹) ^ k := by rw [mul_inv_cancel₀ hdpos.ne', one_mul]
  have hbp_eq : ∀ k, SCCutsPre.bPlus G d O a z k = 1 - ((S k).card : ℝ) * ((d : ℝ)⁻¹) ^ k := fun k => by
    simp [SCCutsPre.bPlus, S]
  have hmono : ∀ J₁ J₂, J₁ ≤ J₂ → SCCutsPre.bPlus G d O a z J₁ ≤ SCCutsPre.bPlus G d O a z J₂ := by
    intro J₁ J₂ hle
    induction J₂, hle using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      refine ih.trans ?_
      rw [hbp_eq k, hbp_eq (k + 1)]; linarith [hratio_step k]
  refine ⟨fun J => ?_, hmono⟩
  have h0 : 0 ≤ SCCutsPre.bPlus G d O a z 0 := by
    rw [hbp_eq 0]; simp only [pow_zero, mul_one]
    have : ((S 0).card : ℝ) ≤ 1 := by exact_mod_cast hS0
    linarith
  exact h0.trans (hmono 0 J (Nat.zero_le J))

/-- Bias bound for any `regCut` inside a `RegAnchor`, from `hP6` and `hP7` (`C3-overlap.md` §5.2). -/
lemma regCut_bias {d R m : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hP6 : SCCutsPre.P6Stmt d) (hP7 : SCCutsPre.P7Stmt d)
    {lamLo : ℝ} (hlo : 0 < lamLo) {lam : V → ℝ} {O I : Finset V}
    (hlamOK : SCCutsPre.LamOK d lamLo lam) (hcrit : ∀ v, v ∉ O → lam v = lamc d)
    {y p_y : V} {D_y : ℕ} (ha : RegAnchor G d O R I y p_y D_y) (hR : 1 ≤ R)
    (hm1 : 1 ≤ m) (hmD : m ≤ D_y) :
    let C7 := Classical.choose hP7
    |SCClock.hcOcc G lam (univ.erase p_y) y - (d : ℝ)⁻¹| ≤
      (2 * C7) * (d : ℝ) ^ (-((1 / 6 : ℝ) * (m : ℝ))) := by
  have hP7_spec := Classical.choose_spec hP7
  set C7 := Classical.choose hP7 with hC7def
  have hC7_0 : 0 ≤ C7 := hP7_spec.1
  have hP7' := hP7_spec.2
  obtain ⟨_, _, hP6'⟩ := hP6
  have hy_notO : y ∉ O := regAnchor_not_mem_O G ha
  obtain ⟨_, _, _, hadj_py, p_anc, v_anc, T_anc, d_y, Inc, hadj_anc, hd_pos, hd_sum, hT_le,
    hp_inc, hchk, hbp_anc, q_y, hq_y, hqy_last, hqy_prev, _, _, _⟩ := ha
  have hdpos : (0 : ℝ) < d := by positivity
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  have hlamB : ∀ v, 0 ≤ lam v ∧ lam v ≤ lamc d := fun v => by
    rcases hlamOK v with h0 | ⟨h1, h2⟩
    · exact ⟨h0 ▸ le_rfl, h0 ▸ (lamc_pos hd).le⟩
    · exact ⟨by linarith, h2⟩
  have hlam_y : lam y = lamc d := hcrit y hy_notO
  set J : ℕ := d ^ R with hJdef
  have hJ1 : 1 ≤ J := Nat.one_le_pow R d (by omega)
  -- `q_y.tail ∈ survivors G O p_anc v_anc d_y`.
  have hq_surv : q_y.tail ∈ SCCutsPre.survivors G O p_anc v_anc d_y := by
    obtain ⟨hh, hnd, hch, hlen, h1, _⟩ := fwdPaths_props G hq_y
    unfold SCCutsPre.survivors
    rw [mem_filter, Walks.mem_pfrom]
    cases q_y with
    | nil => simp at hlen
    | cons a t =>
      cases t with
      | nil => simp at hlen
      | cons b t' =>
        have ha_eq : a = p_anc := Option.some.inj hh
        have hb_eq : b = v_anc := Option.some.inj h1
        rcases ha_eq.symm with rfl; rcases hb_eq.symm with rfl
        simp only [List.tail_cons]
        refine ⟨⟨rfl, (List.nodup_cons.1 hnd).2, (List.isChain_cons_cons.1 hch).2⟩,
          by simp only [List.length_cons] at hlen ⊢; omega, (List.nodup_cons.1 hnd).1, fun v hv => ?_⟩
        obtain ⟨idx, hidx, rfl⟩ := List.mem_iff_getElem.1 hv
        have hlen_t' : t'.length = d_y := by simp only [List.length_cons] at hlen; omega
        have hidx_t' : idx < t'.length := by simp [List.length_dropLast] at hidx; omega
        have hidx_lt : idx + 1 < d_y := by simp [List.length_dropLast] at hidx; omega
        have htake := fwdPath_take G hq_y (j := idx + 1) (by omega)
        have htake_last : ((p_anc :: v_anc :: t').take (idx + 3)).getLastD p_anc = t'.dropLast[idx]'hidx := by
          have htl : ((p_anc :: v_anc :: t').take (idx + 3)).length = idx + 3 := by
            simp only [List.length_take, List.length_cons]; omega
          rw [getLastD_eq_getElem_of_len p_anc htl, List.getElem_take, List.getElem_dropLast hidx]
          rfl
        have hnotO := (hchk.2.2 (idx + 1) (by omega) (by omega) _ htake).1
        rwa [htake_last] at hnotO
  -- Apply `hP6` first conjunct at `J + 4`.
  have hP6_cmp := (hP6' V G hdeg).1 O p_anc v_anc (J + 4) d_y hadj_anc hd_pos
  have hterm_le : ((d : ℝ)⁻¹) ^ d_y * SCCutsPre.bDart G d O
      (q_y.tail.dropLast.getLastD v_anc) (q_y.tail.getLastD v_anc) (J + 4) ≤
      SCCutsPre.bPlus G d O p_anc v_anc (J + 4 + d_y) := by
    have hnn : ∀ l ∈ SCCutsPre.survivors G O p_anc v_anc d_y,
        0 ≤ ((d : ℝ)⁻¹) ^ d_y * SCCutsPre.bDart G d O (l.dropLast.getLastD v_anc) (l.getLastD v_anc) (J + 4) := by
      intro l hl
      refine mul_nonneg (by positivity) ?_
      unfold SCCutsPre.bDart
      split_ifs with hO
      · exact zero_le_one
      · -- `l.dropLast.getLastD v_anc` is adjacent to `l.getLastD v_anc` since `l` is a chain of length `d_y + 1 ≥ 2`.
        simp only [SCCutsPre.survivors, mem_filter, Walks.mem_pfrom] at hl
        obtain ⟨⟨_, _, hch⟩, hlen, _⟩ := hl
        have hlne : l ≠ [] := by intro h; rw [h] at hlen; simp at hlen
        have hdlne : l.dropLast ≠ [] := by
          intro h; have := congrArg List.length h; simp [hlen] at this; omega
        have hsp : l.dropLast ++ [l.getLastD v_anc] = l := by
          have : l.getLastD v_anc = l.getLast hlne := by
            rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hlne]; rfl
          rw [this, List.dropLast_append_getLast hlne]
        rw [← hsp, List.isChain_append] at hch
        have hadj_l := hch.2.2 (l.dropLast.getLastD v_anc)
          ((Walks.getLastD_eq_iff hdlne).1 rfl) (l.getLastD v_anc) rfl
        exact (bPlus_nonneg_and_mono G hd hdeg O hadj_l).1 (J + 4)
    exact (Finset.single_le_sum hnn hq_surv).trans hP6_cmp
  have hqt_last : q_y.tail.getLastD v_anc = y := by
    have hl := (fwdPaths_props G hq_y).2.2.2.1
    cases q_y with
    | nil => simp at hl
    | cons a t =>
      cases t with
      | nil => simp at hl
      | cons b t' =>
        simp only [List.tail_cons]
        rw [← hqy_last, List.getLastD_eq_getLast?, List.getLastD_eq_getLast?,
          List.getLast?_cons_of_ne_nil (List.cons_ne_nil _ _)]
        cases h : (b :: t').getLast? with
        | none => exact absurd (List.getLast?_eq_none_iff.1 h) (List.cons_ne_nil _ _)
        | some w => rfl
  have hqt_prev : q_y.tail.dropLast.getLastD v_anc = p_y := by
    have hl := (fwdPaths_props G hq_y).2.2.2.1
    have hne : q_y.tail.dropLast ≠ [] := by
      intro h; have := congrArg List.length h; simp [hl] at this; omega
    have htl : q_y.tail.dropLast.length = d_y := by simp [hl]
    rw [getLastD_eq_getElem_of_len (n := d_y - 1) v_anc (by omega),
      List.getElem_dropLast (by omega), List.getElem_tail, ← hqy_prev,
      List.getD_eq_getElem q_y p_anc (by omega)]
    congr 1; omega
  rw [hqt_prev, hqt_last, SCCutsPre.bDart, if_neg hy_notO] at hterm_le
  have hhor_le : J + 4 + d_y ≤ jHor d R := by
    unfold jHor
    have hJeq : J ≤ ⌈(d : ℝ) ^ R⌉₊ := by
      rw [hJdef]
      have : ((d ^ R : ℕ) : ℝ) = (d : ℝ) ^ R := by push_cast; rfl
      rw [← this, Nat.ceil_natCast]
    omega
  have hbp_J : SCCutsPre.bPlus G d O p_y y (J + 4) ≤ ((d : ℝ)⁻¹) ^ R := by
    have h1 : SCCutsPre.bPlus G d O p_anc v_anc (J + 4 + d_y) ≤ ((d : ℝ)⁻¹) ^ (1000 * R) :=
      ((bPlus_nonneg_and_mono G hd hdeg O hadj_anc).2 _ _ hhor_le).trans hbp_anc
    have h2 : ((d : ℝ)⁻¹) ^ d_y * SCCutsPre.bPlus G d O p_y y (J + 4) ≤ ((d : ℝ)⁻¹) ^ (1000 * R) :=
      hterm_le.trans h1
    have hinv_pos : 0 < ((d : ℝ)⁻¹) ^ d_y := by positivity
    have h3 : SCCutsPre.bPlus G d O p_y y (J + 4) ≤ ((d : ℝ)⁻¹) ^ (1000 * R - d_y) := by
      have hmul : ((d : ℝ)⁻¹) ^ d_y * ((d : ℝ)⁻¹) ^ (1000 * R - d_y) = ((d : ℝ)⁻¹) ^ (1000 * R) := by
        rw [← pow_add, Nat.add_sub_of_le (by omega)]
      rw [← hmul] at h2
      exact le_of_mul_le_mul_left h2 hinv_pos
    exact h3.trans (pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hd1) (by omega))
  -- Apply `hP7` at `p_y → y` with `J = d^R`.
  have hP7_app := hP7' V G hdeg lam O hlamB hcrit p_y y J hadj_py hlam_y hJ1
  have hsqrt_J : 1 / Real.sqrt (J : ℝ) = (d : ℝ) ^ (-((R : ℝ) / 2)) := by
    rw [hJdef, Nat.cast_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hdpos.le,
      one_div, ← Real.rpow_neg hdpos.le]
    congr 1; ring
  have hsqrt_bp : Real.sqrt (SCCutsPre.bPlus G d O p_y y (J + 4)) ≤ (d : ℝ) ^ (-((R : ℝ) / 2)) := by
    calc Real.sqrt (SCCutsPre.bPlus G d O p_y y (J + 4))
        ≤ Real.sqrt (((d : ℝ)⁻¹) ^ R) := Real.sqrt_le_sqrt hbp_J
      _ = (d : ℝ) ^ (-((R : ℝ) / 2)) := by
          rw [inv_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_neg hdpos.le,
            ← Real.rpow_mul hdpos.le]
          congr 1; ring
  have hexp_le : (d : ℝ) ^ (-((R : ℝ) / 2)) ≤ (d : ℝ) ^ (-((1 / 6 : ℝ) * (m : ℝ))) := by
    refine Real.rpow_le_rpow_of_exponent_le hd1 ?_
    have hm_le : (m : ℝ) ≤ 3 * (R : ℝ) := by exact_mod_cast (show m ≤ 3 * R by omega)
    linarith
  calc |SCClock.hcOcc G lam (univ.erase p_y) y - (d : ℝ)⁻¹|
      ≤ C7 * (1 / Real.sqrt (J : ℝ) + Real.sqrt (SCCutsPre.bPlus G d O p_y y (J + 4))) := hP7_app
    _ ≤ C7 * ((d : ℝ) ^ (-((R : ℝ) / 2)) + (d : ℝ) ^ (-((R : ℝ) / 2))) := by
        rw [hsqrt_J]; gcongr
    _ = (2 * C7) * (d : ℝ) ^ (-((R : ℝ) / 2)) := by ring
    _ ≤ (2 * C7) * (d : ℝ) ^ (-((1 / 6 : ℝ) * (m : ℝ))) := by gcongr

/-- Combined `TstOK` for `⟨p_y, y, regCut G d sl p_y y m, m⟩`. -/
lemma regCut_tstOK {d R m : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hP6 : SCCutsPre.P6Stmt d) (hP7 : SCCutsPre.P7Stmt d)
    (sl : Walks.SlotLabel G d) {lamLo : ℝ} (hlo : 0 < lamLo) {lam : V → ℝ} {O I : Finset V}
    (hlamOK : SCCutsPre.LamOK d lamLo lam) (hcrit : ∀ v, v ∉ O → lam v = lamc d)
    {y p_y : V} {D_y : ℕ} (ha : RegAnchor G d O R I y p_y D_y) (hR : 1 ≤ R)
    (hm1 : 1 ≤ m) (hmD : m ≤ D_y) :
    TstOK G d lam (1 / 6) 1 (2 * Classical.choose hP7) 1
      ⟨p_y, y, regCut G d sl p_y y m, m⟩ := by
  obtain ⟨hcut, _, hrel, hbal, hcr, _⟩ := regCut_props G hd sl hcrit ha hm1 hmD
  have hbias := regCut_bias G hd hdeg hP6 hP7 hlo hlamOK hcrit ha hR hm1 hmD
  refine
    { sc_pos := hm1
      cut := hcut
      bal := hbal
      dep_lo := fun k hk => by
        rw [hrel [] hcut.root_mem, mem_singleton] at hk; simp at hk; rcases hk.symm with rfl
        have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith
      dep_hi := fun k hk => by
        rw [hrel [] hcut.root_mem, mem_singleton] at hk; simp at hk; rcases hk.symm with rfl; linarith
      crit := hcr
      bias := hbias }

/-! ### 4.2 `tval` on `regCut` equals `(1/d) - fwdOcc` (via root `cut_markov_proof`) -/

lemma condE_congr_scale_aux {μ μ' : (V → Bool) → ℝ} {c : ℝ}
    (hc : c ≠ 0) (B : Finset V) (σ : V → Bool) (f : (V → Bool) → ℝ)
    (h : ∀ τ, (∀ w ∈ B, τ w = σ w) → μ τ = c * μ' τ) :
    SCCutsPre.condE μ B f σ = SCCutsPre.condE μ' B f σ := by
  unfold SCCutsPre.condE
  have hnum : (∑ τ, if (∀ w ∈ B, τ w = σ w) then μ τ * f τ else 0) =
      c * ∑ τ, if (∀ w ∈ B, τ w = σ w) then μ' τ * f τ else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun τ _ => ?_
    split_ifs with ht
    · rw [h τ ht]; ring
    · ring
  have hden : (∑ τ, if (∀ w ∈ B, τ w = σ w) then μ τ else 0) =
      c * ∑ τ, if (∀ w ∈ B, τ w = σ w) then μ' τ else 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun τ _ => ?_
    split_ifs with ht
    · rw [h τ ht]
    · ring
  rw [hnum, hden, mul_div_mul_left _ _ hc]

lemma hcZ_pos_aux {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) : 0 < ∑ τ, SCProb.hcWeight G lam τ := by
  have h0 : ∀ τ, 0 ≤ SCProb.hcWeight G lam τ := fun τ => by
    unfold SCProb.hcWeight; split_ifs with h
    · exact Finset.prod_nonneg fun z _ => hlam z
    · exact le_rfl
  have hbot : SCProb.hcWeight G lam (fun _ => false) = 1 := by
    unfold SCProb.hcWeight SCProb.occSet
    have hempty : (univ.filter (fun z : V => (fun _ : V => false) z = true)) = ∅ := by ext z; simp
    rw [hempty]
    have hind : IsIndep G (∅ : Finset V) := fun x hx => absurd hx (by simp)
    simp [hind]
  calc (0 : ℝ) < 1 := one_pos
    _ = SCProb.hcWeight G lam (fun _ => false) := hbot.symm
    _ ≤ ∑ τ, SCProb.hcWeight G lam τ := Finset.single_le_sum (fun τ _ => h0 τ) (mem_univ _)

lemma hcWeight_update_false_eq {lam : V → ℝ} (z : V) (τ : V → Bool) (hτz : τ z = false) :
    SCProb.hcWeight G lam τ = SCProb.hcWeight G (Function.update lam z 0) τ := by
  unfold SCProb.hcWeight
  have hz : z ∉ SCProb.occSet τ := by unfold SCProb.occSet; simp [hτz]
  congr 1
  refine Finset.prod_congr rfl fun w hw => ?_
  have hne : w ≠ z := by rintro rfl; exact hz hw
  rw [Function.update_of_ne hne 0 lam]

lemma hcWeight_update_pos {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) {σ : V → Bool}
    (hσ : 0 < SCProb.hcMu G lam σ) (z : V) :
    0 < SCProb.hcMu G (Function.update lam z 0) (Function.update σ z false) := by
  set lam' := Function.update lam z 0 with hlam'def
  have hlam'0 : ∀ v, 0 ≤ lam' v := fun v => by
    rcases eq_or_ne v z with rfl | hv
    · simp [hlam'def]
    · rw [hlam'def, Function.update_of_ne hv]; exact hlam v
  have hZpos := hcZ_pos_aux G hlam
  have hZ'pos := hcZ_pos_aux G hlam'0
  have hw_pos : 0 < SCProb.hcWeight G lam σ := by
    unfold SCProb.hcMu at hσ; exact (div_pos_iff_of_pos_right hZpos).1 hσ
  have hind : IsIndep G (SCProb.occSet σ) ∧ ∀ w ∈ SCProb.occSet σ, 0 < lam w := by
    unfold SCProb.hcWeight at hw_pos
    split_ifs at hw_pos with h
    · refine ⟨h, fun w hw => ?_⟩
      by_contra hle
      have h0 : lam w = 0 := le_antisymm (not_lt.1 hle) (hlam w)
      rw [Finset.prod_eq_zero hw h0] at hw_pos; exact lt_irrefl 0 hw_pos
    · exact absurd hw_pos (lt_irrefl 0)
  have hocc_sub : SCProb.occSet (Function.update σ z false) = (SCProb.occSet σ).erase z := by
    ext w; unfold SCProb.occSet
    rcases eq_or_ne w z with rfl | hw
    · simp
    · simp [hw]
  have hind' : IsIndep G (SCProb.occSet (Function.update σ z false)) := by
    rw [hocc_sub]
    intro u hu v hv; exact hind.1 u (mem_of_mem_erase hu) v (mem_of_mem_erase hv)
  have hw'_pos : 0 < SCProb.hcWeight G lam' (Function.update σ z false) := by
    unfold SCProb.hcWeight; rw [if_pos hind']
    refine Finset.prod_pos fun w hw => ?_
    rw [hocc_sub, mem_erase] at hw
    rw [hlam'def, Function.update_of_ne hw.1]
    exact hind.2 w hw.2
  unfold SCProb.hcMu; exact div_pos hw'_pos hZ'pos

/-- `tval` on `regCut G d sl p_y y m` equals `(1/d) - fwdOcc G d σ m p_y y` (`overlap.md:20,94`). -/
lemma tval_regCut_eq_fwdOcc {d R m : ℕ} (hd : 2 ≤ d) (sl : Walks.SlotLabel G d)
    {O I : Finset V} {lam : V → ℝ} (hlam0 : ∀ v, 0 ≤ lam v)
    (hcrit : ∀ v, v ∉ O → lam v = lamc d) {y p_y : V} {D_y : ℕ}
    (ha : RegAnchor G d O R I y p_y D_y) (hm1 : 1 ≤ m) (hmD : m ≤ D_y)
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) :
    tval (SCProb.hcMu G lam) ⟨p_y, y, regCut G d sl p_y y m, m⟩ σ =
      (d : ℝ)⁻¹ - SCLarge.fwdOcc G d σ m p_y y := by
  obtain ⟨hcut, _, _, _, hcr, hp_not_bdry⟩ := regCut_props G hd sl hcrit ha hm1 hmD
  set T := regCut G d sl p_y y m with hTdef
  set lam' := Function.update lam p_y 0 with hlam'def
  have hlam'0 : ∀ v, 0 ≤ lam' v := fun v => by
    rcases eq_or_ne v p_y with rfl | hv
    · simp [hlam'def]
    · rw [hlam'def, Function.update_of_ne hv]; exact hlam0 v
  set σ' := Function.update σ p_y false with hσ'def
  have hσ'pos : 0 < SCProb.hcMu G lam' σ' := hcWeight_update_pos G hlam0 hσ p_y
  -- Step 1: rescale `hcMu G lam` to `hcMu G lam'` on `insert p_y (bdry T)` where `p_y` is vacant.
  have hstep1 : SCCutsPre.condE (SCProb.hcMu G lam) (insert p_y (SCCutsPre.bdry d T))
      (SCCutsPre.occB y) σ' =
      SCCutsPre.condE (SCProb.hcMu G lam') (insert p_y (SCCutsPre.bdry d T))
      (SCCutsPre.occB y) σ' := by
    have hZ := hcZ_pos_aux G hlam0
    have hZ' := hcZ_pos_aux G hlam'0
    refine condE_congr_scale_aux (c := (∑ τ, SCProb.hcWeight G lam' τ) / (∑ τ, SCProb.hcWeight G lam τ))
      (by positivity) _ _ _ fun τ hτ => ?_
    have hτp : τ p_y = false := by
      have := hτ p_y (mem_insert_self p_y _); simpa [hσ'def] using this
    unfold SCProb.hcMu
    rw [hcWeight_update_false_eq G p_y τ hτp, ← hlam'def]
    field_simp [hZ.ne', hZ'.ne']
  -- Step 2: drop `p_y` from the conditioning set since `lam' p_y = 0` forces `τ p_y = false`.
  have hstep2 : SCCutsPre.condE (SCProb.hcMu G lam') (insert p_y (SCCutsPre.bdry d T))
      (SCCutsPre.occB y) σ' =
      SCCutsPre.condE (SCProb.hcMu G lam') (SCCutsPre.bdry d T) (SCCutsPre.occB y) σ := by
    have hagree : ∀ τ : V → Bool, (∀ z ∈ SCCutsPre.bdry d T, τ z = σ' z) ↔
        (∀ z ∈ SCCutsPre.bdry d T, τ z = σ z) := by
      intro τ; constructor <;> intro h z hz <;>
        have hne : z ≠ p_y := fun heq => hp_not_bdry (heq ▸ hz)
      · have := h z hz; rwa [hσ'def, Function.update_of_ne hne] at this
      · rw [hσ'def, Function.update_of_ne hne]; exact h z hz
    have hvac : ∀ τ, τ p_y = true → SCProb.hcMu G lam' τ = 0 := fun τ hτp => by
      unfold SCProb.hcMu SCProb.hcWeight
      split_ifs with hind
      · have hp_mem : p_y ∈ SCProb.occSet τ := by unfold SCProb.occSet; simp [hτp]
        rw [Finset.prod_eq_zero hp_mem (by simp [hlam'def]), zero_div]
      · simp
    unfold SCCutsPre.condE
    have hnum : (∑ τ, if (∀ z ∈ insert p_y (SCCutsPre.bdry d T), τ z = σ' z) then
        SCProb.hcMu G lam' τ * SCCutsPre.occB y τ else 0) =
        ∑ τ, if (∀ z ∈ SCCutsPre.bdry d T, τ z = σ z) then
        SCProb.hcMu G lam' τ * SCCutsPre.occB y τ else 0 := by
      refine Finset.sum_congr rfl fun τ _ => ?_
      by_cases hb : ∀ z ∈ SCCutsPre.bdry d T, τ z = σ z
      · by_cases hp : τ p_y = false
        · have hall : ∀ z ∈ insert p_y (SCCutsPre.bdry d T), τ z = σ' z := fun z hz => by
            rcases mem_insert.1 hz with rfl | hz'
            · simp [hσ'def, hp]
            · exact (hagree τ).2 hb z hz'
          rw [if_pos hall, if_pos hb]
        · have hpt : τ p_y = true := by cases h : τ p_y <;> simp_all
          have hnot : ¬ (∀ z ∈ insert p_y (SCCutsPre.bdry d T), τ z = σ' z) := fun h => by
            have := h p_y (mem_insert_self p_y _); simp [hσ'def, hpt] at this
          rw [if_neg hnot, if_pos hb, hvac τ hpt, zero_mul]
      · have hnot : ¬ (∀ z ∈ insert p_y (SCCutsPre.bdry d T), τ z = σ' z) := fun h =>
          hb ((hagree τ).1 fun z hz => h z (mem_insert_of_mem hz))
        rw [if_neg hnot, if_neg hb]
    have hden : (∑ τ, if (∀ z ∈ insert p_y (SCCutsPre.bdry d T), τ z = σ' z) then
        SCProb.hcMu G lam' τ else 0) =
        ∑ τ, if (∀ z ∈ SCCutsPre.bdry d T, τ z = σ z) then SCProb.hcMu G lam' τ else 0 := by
      refine Finset.sum_congr rfl fun τ _ => ?_
      by_cases hb : ∀ z ∈ SCCutsPre.bdry d T, τ z = σ z
      · by_cases hp : τ p_y = false
        · have hall : ∀ z ∈ insert p_y (SCCutsPre.bdry d T), τ z = σ' z := fun z hz => by
            rcases mem_insert.1 hz with rfl | hz'
            · simp [hσ'def, hp]
            · exact (hagree τ).2 hb z hz'
          rw [if_pos hall, if_pos hb]
        · have hpt : τ p_y = true := by cases h : τ p_y <;> simp_all
          have hnot : ¬ (∀ z ∈ insert p_y (SCCutsPre.bdry d T), τ z = σ' z) := fun h => by
            have := h p_y (mem_insert_self p_y _); simp [hσ'def, hpt] at this
          rw [if_neg hnot, if_pos hb, hvac τ hpt]
      · have hnot : ¬ (∀ z ∈ insert p_y (SCCutsPre.bdry d T), τ z = σ' z) := fun h =>
          hb ((hagree τ).1 fun z hz => h z (mem_insert_of_mem hz))
        rw [if_neg hnot, if_neg hb]
    rw [hnum, hden]
  -- Step 3: apply `cut_markov_proof` to rewrite `condE` as `SCHeat.predObs`.
  have hobs_eq : SCCutsPre.occB y = SCCutsPre.rowObs T 0 1 (fun _ => 0) := by
    funext τ; simp [SCCutsPre.rowObs, hcut.root_lab]
  have hlam'_S : ∀ γ ∈ T.S, lam' (T.lab γ) = lamc d := fun γ hγ => by
    have hne : T.lab γ ≠ p_y := hcut.pre_out p_y rfl γ hγ
    rw [hlam'def, Function.update_of_ne hne, hcr γ hγ]
  have hmass_pos : 0 < ∑ τ, if (∀ z ∈ SCCutsPre.bdry d T, τ z = σ z) then SCProb.hcMu G lam' τ else 0 := by
    have hnn : ∀ τ, 0 ≤ if (∀ z ∈ SCCutsPre.bdry d T, τ z = σ z) then SCProb.hcMu G lam' τ else 0 := fun τ => by
      split_ifs
      · exact SCPositive.hcMu_nonneg G hlam'0 τ
      · exact le_rfl
    have hmatch : ∀ z ∈ SCCutsPre.bdry d T, σ' z = σ z := fun z hz => by
      have hne : z ≠ p_y := fun h => hp_not_bdry (h ▸ hz)
      rw [hσ'def, Function.update_of_ne hne]
    calc 0 < SCProb.hcMu G lam' σ' := hσ'pos
      _ = if (∀ z ∈ SCCutsPre.bdry d T, σ' z = σ z) then SCProb.hcMu G lam' σ' else 0 := (if_pos hmatch).symm
      _ ≤ _ := Finset.single_le_sum (fun τ _ => hnn τ) (mem_univ σ')
  have hstep3 : SCCutsPre.condE (SCProb.hcMu G lam') (SCCutsPre.bdry d T) (SCCutsPre.occB y) σ =
      SCHeat.predObs T.S T.P T.lab (fun γ => lam' (T.lab γ)) σ 1 (fun _ => 0) := by
    rw [hobs_eq]
    have hcm := SCCutsPre.N.cut_markov_proof hd V G lam' hlam'0 y (some p_y) T hcut
      (fun γ hγ => by rw [hlam'_S γ hγ]; exact lamc_pos hd) (fun b hb => by
        obtain rfl := Option.some.inj hb; simp [hlam'def])
      0 1 (fun _ => 0) (fun _ h => absurd rfl h) σ hmass_pos
    simpa [SCCutsPre.Mcut] using hcm
  -- Step 4: show `predObs T.S T.P T.lab (fun γ => lam' (T.lab γ)) σ 1 0 = fwdOcc G d σ m p_y y` by `tree_rec`.
  have hstep4 : SCHeat.predObs T.S T.P T.lab (fun γ => lam' (T.lab γ)) σ 1 (fun _ => 0) =
      SCLarge.fwdOcc G d σ m p_y y := by
    unfold SCHeat.predObs
    rw [SCHeat.hcE_linObs]
    simp only [zero_mul, Finset.sum_const_zero, add_zero, one_mul, ← SCHeat.occMsg_nil]
    set S_pin := SCHeat.pinS T.S T.P T.lab σ with hSpindef
    have hlam_pin : ∀ γ ∈ S_pin, 0 ≤ lam' (T.lab γ) := fun γ hγ => hlam'0 _
    -- Prove by induction on `n = m - j` (`1 ≤ n`) for every `q ∈ fwdPaths G p_y y j` (`j + n = m`).
    suffices hrec : ∀ n : ℕ, 1 ≤ n → ∀ j : ℕ, j + n = m →
        ∀ q ∈ SCLarge.fwdPaths G p_y y j,
          SCHeat.occMsg S_pin (fun γ => lam' (T.lab γ)) (pword G d sl q.tail) =
            SCLarge.fwdOcc G d σ n (q.getD j p_y) (q.getLastD p_y) by
      simpa [pword] using hrec m hm1 0 (Nat.zero_add m) [p_y, y] (fwdPaths_zero_mem G ha.2.2.2.1)
    intro n
    induction n with
    | zero => intro h; omega
    | succ n' ih =>
      intro _ j hjm q hq
      set γ := pword G d sl q.tail with hγdef
      have hγS : γ ∈ T.S := by
        simp only [hTdef, regCut, mem_biUnion, mem_range, mem_fwdCutWords_iff]
        exact ⟨j, by omega, q, hq, rfl⟩
      have hγlen : γ.length = j := (fwdCutWords_len_and_lab G sl hq).1
      have hγlab : T.lab γ = q.getLastD p_y := (fwdCutWords_len_and_lab G sl hq).2
      have hlamγ : lam' (T.lab γ) = lamc d := hlam'_S γ hγS
      -- Every forward child `w ∈ kidsF G (q.getD j p_y) (q.getLastD p_y)` corresponds to a unique slot `sl.slot _ w`.
      have hchild_q : ∀ w ∈ kidsF G (q.getD j p_y) (q.getLastD p_y),
          q ++ [w] ∈ SCLarge.fwdPaths G p_y y (j + 1) ∧
          pword G d sl (q ++ [w]).tail = γ ++ [sl.slot (q.getLastD p_y) w] := by
        intro w hw
        have hadj_w : G.Adj (T.lab γ) w := by
          rw [hγlab]; exact (SimpleGraph.mem_neighborFinset G _ _).1 (mem_erase.1 hw).2
        have hw_ne : w ≠ q.getD j p_y := (mem_erase.1 hw).1
        rcases hcut.complete γ hγS w hadj_w with ⟨hne, hpar⟩ | ⟨hnil, hpre⟩ | ⟨i, hi, hlabi⟩
        · exfalso
          cases j with
          | zero => exact hne (List.eq_nil_of_length_eq_zero hγlen)
          | succ j1 =>
            obtain ⟨hdl, hdl_last⟩ := fwdPath_dropLast G hq
            have htail_len : 2 ≤ q.tail.length := by have := (fwdPaths_props G hq).2.2.2.1; simp [this]
            have hdl_tail : q.dropLast.tail = q.tail.dropLast := by
              cases q with | nil => simp at htail_len | cons a t => cases t with | nil => simp at htail_len | cons b t' => rfl
            change w = wlab G d sl y (pword G d sl q.tail).dropLast at hpar
            rw [← pword_dropLast G d sl htail_len, ← hdl_tail,
              (fwdCutWords_len_and_lab G sl hdl).2, hdl_last] at hpar
            exact hw_ne hpar
        · exfalso
          have hj0 : j = 0 := by rw [← hγlen, hnil]; rfl
          subst hj0; rw [fwdPaths_zero_eq G hq] at hw_ne
          exact hw_ne (Option.some.inj hpre).symm
        · have hi_eq : i = sl.slot (q.getLastD p_y) w := by
            have h1 : G.Adj (q.getLastD p_y) w := by rwa [← hγlab]
            have hγlab' : wlab G d sl y γ = q.getLastD p_y := hγlab
            have h2 : T.lab (γ ++ [i]) = slotStep G d sl (q.getLastD p_y) i := by
              change wlab G d sl y (γ ++ [i]) = _; rw [wlab_append, hγlab', wlab_cons, wlab_nil]
            have hslot := h2.symm.trans hlabi
            unfold slotStep at hslot
            split_ifs at hslot with hex
            · have hs := Classical.choose_spec hex; rw [hslot] at hs; exact hs.2.symm
            · exact absurd hslot (G.ne_of_adj h1)
          subst hi_eq
          -- Recover `q' ∈ fwdPaths G p_y y (j + 1)` with `pword q'.tail = γ ++ [slot]` and show `q' = q ++ [w]`.
          have hmem_u : γ ++ [sl.slot (q.getLastD p_y) w] ∈ T.S ∪ T.P := hi
          have hq'_ex : ∃ q' ∈ SCLarge.fwdPaths G p_y y (j + 1),
              pword G d sl q'.tail = γ ++ [sl.slot (q.getLastD p_y) w] := by
            simp only [hTdef, regCut, mem_union, mem_biUnion, mem_range, mem_fwdCutWords_iff] at hmem_u
            rcases hmem_u with ⟨j', _, q', hq', heq⟩ | ⟨q', hq', heq⟩
            · have hl := (fwdCutWords_len_and_lab G sl hq').1
              rw [heq] at hl; simp [hγlen] at hl; subst hl; exact ⟨q', hq', heq⟩
            · have hl := (fwdCutWords_len_and_lab G sl hq').1
              rw [heq] at hl; simp [hγlen] at hl; subst hl; exact ⟨q', hq', heq⟩
          obtain ⟨q', hq', hq'eq⟩ := hq'_ex
          have hq'last : q'.getLastD p_y = w := by
            rw [← (fwdCutWords_len_and_lab G sl hq').2, hq'eq]; exact hlabi
          have hq'dl : q'.dropLast = q := by
            obtain ⟨hdl', _⟩ := fwdPath_dropLast G hq'
            have htail_len : 2 ≤ q'.tail.length := by have := (fwdPaths_props G hq').2.2.2.1; simp [this]
            have hdl_tail : q'.dropLast.tail = q'.tail.dropLast := by
              cases q' with | nil => simp at htail_len | cons a t => cases t with | nil => simp at htail_len | cons b t' => rfl
            have hp : pword G d sl q'.dropLast.tail = pword G d sl q.tail := by
              rw [hdl_tail, pword_dropLast G d sl htail_len, hq'eq, List.dropLast_concat]
            have h1 := (fwdPaths_props G hdl').2.2.2.2.1
            have h2 := (fwdPaths_props G hq).2.2.2.2.1
            have hc1 := (fwdPaths_props G hdl').2.2.1
            have hc2 := (fwdPaths_props G hq).2.2.1
            have hhh1 := (fwdPaths_props G hdl').1
            have hhh2 := (fwdPaths_props G hq).1
            cases hq'd : q'.dropLast with
            | nil => rw [hq'd] at hhh1; simp at hhh1
            | cons a1 t1 =>
              cases hqc : q with
              | nil => rw [hqc] at hhh2; simp at hhh2
              | cons a2 t2 =>
                rw [hq'd] at hhh1 h1 hc1 hp
                rw [hqc] at hhh2 h2 hc2 hp
                have ha : a1 = a2 := (Option.some.inj hhh1).trans (Option.some.inj hhh2).symm
                subst ha
                have hhd1 : t1.head? = some y := by cases t1 with | nil => simp at h1 | cons b s => simpa using h1
                have hhd2 : t2.head? = some y := by cases t2 with | nil => simp at h2 | cons b s => simpa using h2
                have ht_eq := pword_inj G d sl hhd1 hhd2 (List.isChain_cons.1 hc1).2 (List.isChain_cons.1 hc2).2 hp
                rw [ht_eq]
          have hq'ne : q' ≠ [] := by have := (fwdPaths_props G hq').2.2.2.1; intro h; rw [h] at this; simp at this
          have hq'_eq : q' = q ++ [w] := by
            have : w = q'.getLast hq'ne := by
              rw [← hq'last, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hq'ne]; rfl
            rw [← hq'dl, this, List.dropLast_append_getLast hq'ne]
          subst hq'_eq
          exact ⟨hq', hq'eq⟩
      rw [SCHeat.tree_rec S_pin (fun δ => lam' (T.lab δ)) hlam_pin γ]
      cases n' with
      | zero =>
        -- `j = m - 1`: children of `γ` are leaves in `T.P`, so none are in `S_pin ⊆ T.S`.
        have hno_child : ∀ c : Fin (d + 1), γ ++ [c] ∉ S_pin := fun c hc => by
          have h1 : γ ++ [c] ∈ T.S := (mem_filter.1 hc).1
          simp only [hTdef, regCut, mem_biUnion, mem_range, mem_fwdCutWords_iff] at h1
          obtain ⟨j', hj', q', hq', heq⟩ := h1
          have hl := (fwdCutWords_len_and_lab G sl hq').1
          rw [heq] at hl; simp [hγlen] at hl; omega
        have hchild0 : ∀ c : Fin (d + 1), SCHeat.occMsg S_pin (fun δ => lam' (T.lab δ)) (γ ++ [c]) = 0 :=
          fun c => by rw [SCHeat.tree_rec S_pin _ hlam_pin, if_neg (hno_child c)]
        have hpin_iff : γ ∈ S_pin ↔ ∀ w ∈ kidsF G (q.getD j p_y) (q.getLastD p_y), σ w = false := by
          simp only [hSpindef, SCHeat.pinS, mem_filter, hγS, true_and]
          constructor
          · intro h w hw
            obtain ⟨hqw, hpw⟩ := hchild_q w hw
            have hmemP : γ ++ [sl.slot (q.getLastD p_y) w] ∈ T.P :=
              (mem_fwdCutWords_iff G sl).2 ⟨q ++ [w], by rwa [show m = j + 1 by omega], hpw⟩
            have hlabw : T.lab (γ ++ [sl.slot (q.getLastD p_y) w]) = w := by
              change wlab G d sl y _ = w
              rw [← hpw, (fwdCutWords_len_and_lab G sl hqw).2]; simp
            have h0 := h (γ ++ [sl.slot (q.getLastD p_y) w]) hmemP (by simp)
            rwa [hlabw] at h0
          · intro h δ hδP hdl
            obtain ⟨q', hq', rfl⟩ := (mem_fwdCutWords_iff G sl).1 hδP
            have hq'len := (fwdPaths_props G hq').2.2.2.1
            have hq'tail_ne : q'.tail ≠ [] := by
              cases q' with | nil => simp at hq'len | cons a t => cases t with | nil => simp at hq'len | cons b t' => simp
            have hq'w_mem : q'.getLastD p_y ∈ kidsF G (q.getD j p_y) (q.getLastD p_y) := by
              -- `q'.dropLast = q` since `pword q'.dropLast.tail = γ = pword q.tail`.
              have htail_len : 2 ≤ q'.tail.length := by simp [hq'len]; omega
              have hdl_tail : q'.dropLast.tail = q'.tail.dropLast := by
                cases q' with | nil => simp at hq'len | cons a t => cases t with | nil => simp at hq'len | cons b t' => rfl
              obtain ⟨hdl', hdl'_last⟩ := fwdPath_dropLast G (r := j) (by rwa [show j + 1 = m by omega])
              have hp : pword G d sl q'.dropLast.tail = pword G d sl q.tail := by
                rw [hdl_tail, pword_dropLast G d sl htail_len, hdl]
              have hq'dl_eq : q'.dropLast = q := by
                have hhh1 := (fwdPaths_props G hdl').1
                have hhh2 := (fwdPaths_props G hq).1
                have h1 := (fwdPaths_props G hdl').2.2.2.2.1
                have h2 := (fwdPaths_props G hq).2.2.2.2.1
                have hc1 := (fwdPaths_props G hdl').2.2.1
                have hc2 := (fwdPaths_props G hq).2.2.1
                cases hq'd : q'.dropLast with
                | nil => rw [hq'd] at hhh1; simp at hhh1
                | cons a1 t1 =>
                  cases hqc : q with
                  | nil => rw [hqc] at hhh2; simp at hhh2
                  | cons a2 t2 =>
                    rw [hq'd] at hhh1 h1 hc1 hp; rw [hqc] at hhh2 h2 hc2 hp
                    have ha : a1 = a2 := (Option.some.inj hhh1).trans (Option.some.inj hhh2).symm
                    subst ha
                    have hhd1 : t1.head? = some y := by cases t1 with | nil => simp at h1 | cons b s => simpa using h1
                    have hhd2 : t2.head? = some y := by cases t2 with | nil => simp at h2 | cons b s => simpa using h2
                    rw [pword_inj G d sl hhd1 hhd2 (List.isChain_cons.1 hc1).2 (List.isChain_cons.1 hc2).2 hp]
              unfold kidsF; rw [mem_erase, SimpleGraph.mem_neighborFinset]
              refine ⟨?_, ?_⟩
              · have hq'nd := (fwdPaths_props G hq').2.1
                have hdl_len : q'.dropLast.length = j + 2 := by simp [hq'len]; omega
                have hlast_e : q'.getLastD p_y = q'[j + 2]'(by omega) :=
                  getLastD_eq_getElem_of_len p_y (by omega)
                have hprev_e : q.getD j p_y = q'[j]'(by omega) := by
                  rw [← hq'dl_eq, List.getD_eq_getElem _ _ (by omega : j < q'.dropLast.length),
                    List.getElem_dropLast (by omega)]
                rw [hlast_e, hprev_e]
                intro heq
                have hinj := (List.nodup_iff_injective_getElem.1 hq'nd)
                  (a₁ := ⟨j + 2, by omega⟩) (a₂ := ⟨j, by omega⟩) heq
                simp at hinj
              · rw [← hq'dl_eq, hdl'_last]
                have hadj' := (fwdPaths_props G hq').2.2.2.2.2
                rwa [show m = j + 1 by omega] at hadj'
            have hlab' : T.lab (pword G d sl q'.tail) = q'.getLastD p_y :=
              (fwdCutWords_len_and_lab G sl hq').2
            rw [hlab']; exact h _ hq'w_mem
        by_cases hall : ∀ w ∈ kidsF G (q.getD j p_y) (q.getLastD p_y), σ w = false
        · rw [if_pos (hpin_iff.2 hall), hlamγ]
          have hprod : ∏ w ∈ (G.neighborFinset (q.getLastD p_y)).erase (q.getD j p_y),
              (1 - SCPositive.spinR σ w) = 1 :=
            Finset.prod_eq_one fun w hw => by simp [SCPositive.spinR, hall w hw]
          unfold parOcc SCLarge.fwdOcc
          simp only [SCLarge.fwdOcc, hchild0, sub_zero, Finset.prod_const_one, mul_one]
          rw [hprod]; simp
        · rw [if_neg (fun h => hall (hpin_iff.1 h))]
          push Not at hall
          obtain ⟨w₀, hw₀, hne⟩ := hall
          have htrue : σ w₀ = true := by cases h : σ w₀ <;> simp_all
          have hprod : ∏ w ∈ (G.neighborFinset (q.getLastD p_y)).erase (q.getD j p_y),
              (1 - SCPositive.spinR σ w) = 0 :=
            Finset.prod_eq_zero hw₀ (by simp [SCPositive.spinR, htrue])
          unfold SCLarge.fwdOcc; simp only [SCLarge.fwdOcc]; rw [hprod]; simp
      | succ n'' =>
        -- `j ≤ m - 2`: `γ` has NO leaves as children (leaves are at depth `m`), so `γ ∈ S_pin` unconditionally!
        have hγ_pin : γ ∈ S_pin := by
          simp only [hSpindef, SCHeat.pinS, mem_filter, hγS, true_and]
          intro δ hδP hdl
          obtain ⟨q', hq', rfl⟩ := (mem_fwdCutWords_iff G sl).1 hδP
          have hl := (fwdCutWords_len_and_lab G sl hq').1
          have := congrArg List.length hdl
          simp [hl, hγlen] at this; omega
        rw [if_pos hγ_pin, hlamγ]
        unfold parOcc SCLarge.fwdOcc
        -- Match the product over `c : Fin (d + 1)` with the product over `kidsF G (q.getD j p_y) (q.getLastD p_y)`.
        set KF := kidsF G (q.getD j p_y) (q.getLastD p_y) with hKFdef
        have hprod_eq : ∏ c : Fin (d + 1), (1 - SCHeat.occMsg S_pin (fun δ => lam' (T.lab δ)) (γ ++ [c])) =
            ∏ w ∈ KF, (1 - SCLarge.fwdOcc G d σ (n'' + 1) (q.getLastD p_y) w) := by
          let f : V → Fin (d + 1) := fun w => sl.slot (q.getLastD p_y) w
          have hfinj : Set.InjOn f (KF : Set V) := fun w₁ hw₁ w₂ hw₂ heq =>
            sl.inj ((SimpleGraph.mem_neighborFinset G _ _).1 (mem_erase.1 hw₁).2)
              ((SimpleGraph.mem_neighborFinset G _ _).1 (mem_erase.1 hw₂).2) heq
          have hsub_prod : ∏ c : Fin (d + 1), (1 - SCHeat.occMsg S_pin (fun δ => lam' (T.lab δ)) (γ ++ [c])) =
              ∏ c ∈ KF.image f, (1 - SCHeat.occMsg S_pin (fun δ => lam' (T.lab δ)) (γ ++ [c])) := by
            symm
            refine Finset.prod_subset (subset_univ _) fun c _ hc => ?_
            have hnot_spin : γ ++ [c] ∉ S_pin := fun hc_in => by
              have hS' : γ ++ [c] ∈ T.S := (mem_filter.1 hc_in).1
              have hadj_c : G.Adj (T.lab γ) (T.lab (γ ++ [c])) := by
                have := hcut.adj (γ ++ [c]) (mem_union_left _ hS') (by simp)
                simpa using this
              have hne_prev : T.lab (γ ++ [c]) ≠ q.getD j p_y := by
                have hnb := hcut.no_back γ c (mem_union_left _ hS')
                cases j with
                | zero =>
                  have hγ0 : γ = [] := List.eq_nil_of_length_eq_zero hγlen
                  rw [fwdPaths_zero_eq G hq]
                  intro heq
                  rw [hγ0] at heq
                  simp only [List.nil_append, List.getD_cons_zero] at heq
                  exact hnb.2 hγ0 (congrArg some heq.symm)
                | succ j1 =>
                  have hγne : γ ≠ [] := List.ne_nil_of_length_pos (by omega)
                  obtain ⟨hdl, hdl_last⟩ := fwdPath_dropLast G hq
                  have htail_len : 2 ≤ q.tail.length := by have := (fwdPaths_props G hq).2.2.2.1; simp [this]
                  have hdl_tail : q.dropLast.tail = q.tail.dropLast := by
                    cases q with | nil => simp at htail_len | cons a t => cases t with | nil => simp at htail_len | cons b t' => rfl
                  have hpar_eq : T.lab γ.dropLast = q.getD (j1 + 1) p_y := by
                    change wlab G d sl y (pword G d sl q.tail).dropLast = _
                    rw [← pword_dropLast G d sl htail_len, ← hdl_tail,
                      (fwdCutWords_len_and_lab G sl hdl).2, hdl_last]
                  rw [← hpar_eq]; exact hnb.1 hγne
              have hw_KF : T.lab (γ ++ [c]) ∈ KF := by
                unfold KF kidsF; rw [mem_erase, SimpleGraph.mem_neighborFinset, ← hγlab]
                exact ⟨hne_prev, hadj_c⟩
              have hc_eq : f (T.lab (γ ++ [c])) = c := by
                have h1 : G.Adj (q.getLastD p_y) (T.lab (γ ++ [c])) := by rwa [← hγlab]
                have hγlab' : wlab G d sl y γ = q.getLastD p_y := hγlab
                have h2 : T.lab (γ ++ [c]) = slotStep G d sl (q.getLastD p_y) c := by
                  change wlab G d sl y (γ ++ [c]) = _; rw [wlab_append, hγlab', wlab_cons, wlab_nil]
                unfold slotStep at h2
                split_ifs at h2 with hex
                · have hs := Classical.choose_spec hex; rw [← h2] at hs; exact hs.2
                · exact absurd h2.symm (G.ne_of_adj h1)
              exact hc (mem_image.2 ⟨T.lab (γ ++ [c]), hw_KF, hc_eq⟩)
            rw [SCHeat.tree_rec S_pin _ hlam_pin, if_neg hnot_spin, sub_zero]
          rw [hsub_prod, Finset.prod_image hfinj]
          refine Finset.prod_congr rfl fun w hw => ?_
          obtain ⟨hqw, hpw⟩ := hchild_q w hw
          have hih := ih (by omega) (j + 1) (by omega) (q ++ [w]) hqw
          have hprev_qw : (q ++ [w]).getD (j + 1) p_y = q.getLastD p_y := by
            have hl := (fwdPaths_props G hq).2.2.2.1
            rw [List.getD_eq_getElem _ _ (by simp [hl]),
              List.getElem_append_left (by omega : j + 1 < q.length),
              ← getLastD_eq_getElem_of_len p_y hl]
          have hlast_qw : (q ++ [w]).getLastD p_y = w := by simp
          rw [hpw, hprev_qw, hlast_qw] at hih
          rw [hih]
        rw [hprod_eq, hKFdef]; rfl
  unfold tval
  rw [hstep1, hstep2, hstep3, hstep4]

end regCuts

/-! ## Section 5: `freeS`/`TruncFull` mechanics, `thetaInf` Master Theorem, and `thetaB` test bounds -/

section defectBounds

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ### 5.1 Word-tree (`freeS`, `shiftS`, `Iocc`, `trunc1`) and `RegAnchor` bridges -/

lemma hcMu_pos_indep {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) {σ : V → Bool}
    (hσ : 0 < SCProb.hcMu G lam σ) :
    IsIndep G (SCProb.occSet σ) ∧ (∀ w, σ w = true → 0 < lam w) ∧
    ∀ u v, G.Adj u v → σ u = true → σ v = false := by
  have hZpos := hcZ_pos_aux G hlam
  have hw_pos : 0 < SCProb.hcWeight G lam σ := by
    unfold SCProb.hcMu at hσ; exact (div_pos_iff_of_pos_right hZpos).1 hσ
  have hind : IsIndep G (SCProb.occSet σ) ∧ ∀ w ∈ SCProb.occSet σ, 0 < lam w := by
    unfold SCProb.hcWeight at hw_pos
    split_ifs at hw_pos with h
    · refine ⟨h, fun w hw => ?_⟩
      by_contra hle
      have h0 : lam w = 0 := le_antisymm (not_lt.1 hle) (hlam w)
      rw [Finset.prod_eq_zero hw h0] at hw_pos; exact lt_irrefl 0 hw_pos
    · exact absurd hw_pos (lt_irrefl 0)
  refine ⟨hind.1, fun w hw => hind.2 w (by unfold SCProb.occSet; simp [hw]), fun u v huv hu => ?_⟩
  by_contra hv
  have hvt : σ v = true := by cases h : σ v <;> simp_all
  have hu' : u ∈ SCProb.occSet σ := by unfold SCProb.occSet; simp [hu]
  have hv' : v ∈ SCProb.occSet σ := by unfold SCProb.occSet; simp [hvt]
  exact hind.1 u hu' v hv' huv

lemma mem_shiftS_iff {α : Type*} [DecidableEq α] (S : Finset (List α)) (v u : List α) :
    u ∈ SCHeat.shiftS S v ↔ v ++ u ∈ S := by
  unfold SCHeat.shiftS SCHeat.subtree
  simp only [mem_image, mem_filter]
  constructor
  · rintro ⟨γ, ⟨hγ, ⟨s, rfl⟩⟩, hdrop⟩
    simp at hdrop; rwa [← hdrop]
  · intro h
    exact ⟨v ++ u, ⟨h, List.prefix_append v u⟩, by simp⟩

lemma mem_Iocc_iff {d : ℕ} (sl : Walks.SlotLabel G d) (lam : V → ℝ) (I : Finset V) (r : V)
    (σ : V → Bool) (v0 u : Wd d) :
    u ∈ ((occW G d sl lam I r σ).filter (fun γ => v0 <+: γ)).image (fun γ => γ.drop v0.length) ↔
      v0 ++ u ∈ freeS G d sl lam I r σ ∧ σ (wlab G d sl r (v0 ++ u)) = true := by
  simp only [mem_image, mem_filter, occW]
  constructor
  · rintro ⟨γ, ⟨⟨hγ, hσ⟩, ⟨s, rfl⟩⟩, hdrop⟩
    simp at hdrop; subst hdrop; exact ⟨hγ, hσ⟩
  · rintro ⟨h1, h2⟩
    exact ⟨v0 ++ u, ⟨⟨h1, h2⟩, List.prefix_append v0 u⟩, by simp⟩

lemma freeS_word_path {d : ℕ} (sl : Walks.SlotLabel G d) {lamLo : ℝ} {lam : V → ℝ}
    {I : Finset V} {r : V} (hT : TreeReg G d lamLo lam I r) (σ : V → Bool) {w : Wd d}
    (hw : w ∈ freeS G d sl lam I r σ) :
    ∃ γ ∈ ipath G I r, pword G d sl γ = w ∧ wlab G d sl r w = γ.getLastD r ∧
      w.length = γ.length - 1 ∧ 0 < lam (wlab G d sl r w) ∧
      ∀ y, G.Adj (wlab G d sl r w) y → y ∉ I → σ y = false := by
  obtain ⟨γ, hγ, ⟨hpos, hext⟩, rfl⟩ := (mem_freeS_iff G d sl lam I r σ w).1 hw
  obtain ⟨⟨hhd, _, hch⟩, _⟩ := (mem_ipath G).1 hγ
  have hlab := wlab_pword G d sl hhd hch
  exact ⟨γ, hγ, rfl, hlab, pword_length G d sl (ne_nil_of_mem_ipath G hγ),
    hlab.symm ▸ hpos, fun y hy1 hy2 => hext y (hlab ▸ hy1) hy2⟩

lemma freeS_lam_bounds {d : ℕ} (hd : 2 ≤ d) (sl : Walks.SlotLabel G d) {lamLo : ℝ} (hlo : 0 < lamLo)
    {lam : V → ℝ} {I : Finset V} {r : V} (hT : TreeReg G d lamLo lam I r) (σ : V → Bool) :
    ∀ w ∈ freeS G d sl lam I r σ, 0 ≤ lam (wlab G d sl r w) ∧ lam (wlab G d sl r w) ≤ lamc d := by
  intro w hw
  obtain ⟨γ, hγ, _, hlab, _, _, _⟩ := freeS_word_path G sl hT σ hw
  rw [hlab]
  rcases hT.lam_ok _ (getLastD_mem_I G hγ) with h0 | ⟨h1, h2⟩
  · exact ⟨h0 ▸ le_rfl, h0 ▸ (lamc_pos hd).le⟩
  · exact ⟨by linarith, h2⟩

lemma freeS_child_adj {d : ℕ} (sl : Walks.SlotLabel G d) {lamLo : ℝ} {lam : V → ℝ}
    {I : Finset V} {r : V} (hT : TreeReg G d lamLo lam I r) (σ : V → Bool)
    {w : Wd d} {c : Fin (d + 1)} (hw : w ∈ freeS G d sl lam I r σ)
    (hwc : w ++ [c] ∈ freeS G d sl lam I r σ) :
    G.Adj (wlab G d sl r w) (wlab G d sl r (w ++ [c])) := by
  obtain ⟨γ₁, hγ₁, hp1, hl1, hlen1, _, _⟩ := freeS_word_path G sl hT σ hw
  obtain ⟨γ₂, hγ₂, hp2, hl2, hlen2, _, _⟩ := freeS_word_path G sl hT σ hwc
  have h2len : 2 ≤ γ₂.length := by simp at hlen2; omega
  have hne2 : γ₂ ≠ [] := ne_nil_of_mem_ipath G hγ₂
  have hdl_ne : γ₂.dropLast ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hdl_ip : γ₂.dropLast ∈ ipath G I r :=
    prefix_mem_ipath G hγ₂ (List.dropLast_prefix γ₂) hdl_ne
  have hdl_pw : pword G d sl γ₂.dropLast = pword G d sl γ₁ := by
    rw [pword_dropLast G d sl h2len, hp2, List.dropLast_concat, hp1]
  have hdl_eq : γ₂.dropLast = γ₁ :=
    pword_inj G d sl ((mem_ipath G).1 hdl_ip).1.1 ((mem_ipath G).1 hγ₁).1.1
      ((mem_ipath G).1 hdl_ip).1.2.2 ((mem_ipath G).1 hγ₁).1.2.2 hdl_pw
  have hsp : γ₁ ++ [γ₂.getLastD r] = γ₂ := by
    have : γ₂.getLastD r = γ₂.getLast hne2 := by
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne2]; rfl
    rw [← hdl_eq, this, List.dropLast_append_getLast hne2]
  have hch := ((mem_ipath G).1 hγ₂).1.2.2
  rw [← hsp, List.isChain_append] at hch
  rw [hl1, hl2]
  exact hch.2.2 (γ₁.getLastD r) ((Walks.getLastD_eq_iff (ne_nil_of_mem_ipath G hγ₁)).1 rfl)
    (γ₂.getLastD r) rfl

lemma freeS_branch {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d + 1) (sl : Walks.SlotLabel G d)
    {lamLo : ℝ} {lam : V → ℝ} {I : Finset V} {r : V} (hT : TreeReg G d lamLo lam I r)
    (σ : V → Bool) {w : Wd d} (hw : w ∈ freeS G d sl lam I r σ) (hwne : w ≠ []) :
    (univ.filter (fun c : Fin (d + 1) => w ++ [c] ∈ freeS G d sl lam I r σ)).card ≤ d := by
  obtain ⟨γ, hγ, hp, hl, hlen, _, _⟩ := freeS_word_path G sl hT σ hw
  have hne : γ ≠ [] := ne_nil_of_mem_ipath G hγ
  have hlen2 : 2 ≤ γ.length := by
    have : 1 ≤ w.length := List.length_pos_iff.2 hwne; omega
  have hdl_ne : γ.dropLast ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  set y := γ.getLastD r with hydef
  set p := γ.dropLast.getLastD r with hpdef
  have hadj_yp : G.Adj y p := by
    have hsp : γ.dropLast ++ [y] = γ := by
      have : y = γ.getLast hne := by
        rw [hydef, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne]; rfl
      rw [this, List.dropLast_append_getLast hne]
    have hch := ((mem_ipath G).1 hγ).1.2.2
    rw [← hsp, List.isChain_append] at hch
    exact (hch.2.2 p ((Walks.getLastD_eq_iff hdl_ne).1 rfl) y rfl).symm
  have hmap : ∀ c ∈ univ.filter (fun c : Fin (d + 1) => w ++ [c] ∈ freeS G d sl lam I r σ),
      slotStep G d sl y c ∈ (G.neighborFinset y).erase p ∧
      sl.slot y (slotStep G d sl y c) = c := by
    intro c hc
    have hwc : w ++ [c] ∈ freeS G d sl lam I r σ := (mem_filter.1 hc).2
    obtain ⟨γ₂, hγ₂, hp2, hl2, hlen2', _, _⟩ := freeS_word_path G sl hT σ hwc
    have h2l : 2 ≤ γ₂.length := by simp at hlen2'; omega
    have hdl2_ne : γ₂.dropLast ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    have hdl2_ip : γ₂.dropLast ∈ ipath G I r :=
      prefix_mem_ipath G hγ₂ (List.dropLast_prefix γ₂) hdl2_ne
    have hdl2_eq : γ₂.dropLast = γ :=
      pword_inj G d sl ((mem_ipath G).1 hdl2_ip).1.1 ((mem_ipath G).1 hγ).1.1
        ((mem_ipath G).1 hdl2_ip).1.2.2 ((mem_ipath G).1 hγ).1.2.2
        (by rw [pword_dropLast G d sl h2l, hp2, List.dropLast_concat, hp])
    set z := γ₂.getLastD r with hzdef
    have hne2 := ne_nil_of_mem_ipath G hγ₂
    have hsp2 : γ ++ [z] = γ₂ := by
      have : z = γ₂.getLast hne2 := by
        rw [hzdef, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne2]; rfl
      rw [← hdl2_eq, this, List.dropLast_append_getLast hne2]
    have hadj_yz : G.Adj y z := by
      have hch2 := ((mem_ipath G).1 hγ₂).1.2.2
      rw [← hsp2, List.isChain_append] at hch2
      exact hch2.2.2 y ((Walks.getLastD_eq_iff hne).1 rfl) z rfl
    have hz_ne_p : z ≠ p := by
      have hnd2 := ((mem_ipath G).1 hγ₂).1.2.1
      rw [← hsp2, List.nodup_append] at hnd2
      have hp_in : p ∈ γ := List.dropLast_subset γ (getLastD_mem hdl_ne r)
      intro h; exact hnd2.2.2 p hp_in z (List.mem_singleton_self z) h.symm
    have hslot_c : sl.slot y z = c := by
      have h1 : pword G d sl (γ ++ [z]) = w ++ [sl.slot y z] := by
        rw [pword_append_singleton G d sl hne r z, hp]
      rw [hsp2, hp2] at h1
      simpa using h1.symm
    have hstep_z : slotStep G d sl y c = z := by rw [← hslot_c, slotStep_slot G d sl hadj_yz]
    rw [hstep_z]
    exact ⟨mem_erase.2 ⟨hz_ne_p, (SimpleGraph.mem_neighborFinset G y z).2 hadj_yz⟩, hslot_c⟩
  have hcard := Finset.card_le_card_of_injOn (slotStep G d sl y) (fun c hc => (hmap c hc).1)
    (fun c₁ hc₁ c₂ hc₂ heq => by
      rw [← (hmap c₁ hc₁).2, ← (hmap c₂ hc₂).2, heq])
  refine hcard.trans ?_
  rw [card_erase_of_mem ((SimpleGraph.mem_neighborFinset G y p).2 hadj_yp),
    SimpleGraph.card_neighborFinset_eq_degree]
  have := hdeg y; omega

lemma getLastD_append_singleton {α : Type*} (l : List α) (x d : α) :
    (l ++ [x]).getLastD d = x := by
  simp [List.getLastD_eq_getLast?]

lemma lev_Iocc_sub_level_trunc1 {d : ℕ} (sl : Walks.SlotLabel G d) {lamLo : ℝ} {lam : V → ℝ}
    (hlam0 : ∀ v, 0 ≤ lam v) {I : Finset V} {r : V} (hT : TreeReg G d lamLo lam I r)
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) (v0 : Wd d) (l : ℕ) :
    let S := SCHeat.shiftS (freeS G d sl lam I r σ) v0
    let Iocc := ((occW G d sl lam I r σ).filter (fun γ => v0 <+: γ)).image (fun γ => γ.drop v0.length)
    SCHeat.lev l Iocc ⊆ SCHeat.level (SCHeat.trunc1 S l (SCHeat.lev (l + 1) Iocc)) l := by
  dsimp only
  intro u hu
  simp only [SCHeat.lev, mem_filter] at hu
  obtain ⟨⟨huS, huσ⟩, hulen⟩ := (mem_Iocc_iff G sl lam I r σ v0 u).1 hu.1, hu.2
  simp only [SCHeat.level, SCHeat.trunc1, mem_filter]
  refine ⟨⟨⟨(mem_shiftS_iff _ v0 u).2 huS, le_of_eq hulen⟩, fun s hs hdl => ?_⟩, hulen⟩
  simp only [SCHeat.lev, mem_filter] at hs
  obtain ⟨hsS, hsσ⟩ := (mem_Iocc_iff G sl lam I r σ v0 s).1 hs.1
  have hsne : s ≠ [] := by intro h; rw [h] at hs; simp at hs
  have hsp : u ++ [s.getLast hsne] = s := by
    rw [← hdl, List.dropLast_append_getLast hsne]
  have hadj := freeS_child_adj G sl hT σ huS (c := s.getLast hsne) (by rw [List.append_assoc, hsp]; exact hsS)
  have hsf : σ (wlab G d sl r (v0 ++ u ++ [s.getLast hsne])) = false :=
    (hcMu_pos_indep G hlam0 hσ).2.2 _ _ hadj huσ
  rw [List.append_assoc, hsp] at hsf
  simp [hsσ] at hsf

lemma truncPin_trunc1_eq {α : Type*} [DecidableEq α] (S Iocc : Finset (List α)) {l : ℕ}
    (hl : 1 ≤ l) :
    SCHeat.truncPin (SCHeat.trunc1 S l (SCHeat.lev (l + 1) Iocc)) l (SCHeat.lev l Iocc) =
      SCHeat.trunc1 S (l - 1) (SCHeat.lev l Iocc) := by
  ext w
  simp only [SCHeat.truncPin, SCHeat.trunc1, mem_filter]
  constructor
  · rintro ⟨⟨⟨⟨hwS, _⟩, _⟩, hwlt⟩, hpin⟩
    exact ⟨⟨hwS, by omega⟩, hpin⟩
  · rintro ⟨⟨hwS, hwle⟩, hpin⟩
    refine ⟨⟨⟨⟨hwS, by omega⟩, fun s hs hdl => ?_⟩, by omega⟩, hpin⟩
    simp only [SCHeat.lev, mem_filter] at hs
    have := congrArg List.length hdl
    simp [hs.2] at this; omega

lemma regAnchor_cons_fwdPath {d R : ℕ} {O I : Finset V} {y p_y z : V} {D_y j : ℕ}
    (ha : RegAnchor G d O R I y p_y D_y) (hD2 : 2 ≤ D_y) (hz : z ∈ kidsF G p_y y)
    (hj : j < D_y - 1) {q' : List V} (hq' : q' ∈ SCLarge.fwdPaths G y z j) :
    p_y :: q' ∈ SCLarge.fwdPaths G p_y y (j + 1) ∧
    (p_y :: q').getLastD p_y = q'.getLastD y ∧
    (p_y :: q').getD (j + 1) p_y = q'.getD j y := by
  obtain ⟨_, _, _, _, p_anc, v_anc, T_anc, d_y, Inc, _, _, hd_sum, hT_le,
    hp_inc, hchk, _, q, hq, hqlast, hqprev, _, _, _⟩ := ha
  have hz_kids_q : z ∈ kidsF G (q.getD d_y p_anc) (q.getLastD p_anc) := by
    rwa [hqprev, hqlast]
  have hqz : q ++ [z] ∈ SCLarge.fwdPaths G p_anc v_anc (d_y + 1) :=
    fwdPath_extend G hchk hp_inc hq (by omega) hz_kids_q
  have hlen_q := (fwdPaths_props G hq).2.2.2.1
  have hlen_q' := (fwdPaths_props G hq').2.2.2.1
  have hqz_last : (q ++ [z]).getLastD p_anc = z := by simp
  have hqz_prev : (q ++ [z]).getD (d_y + 1) p_anc = y := by
    rw [List.getD_eq_getElem _ _ (by simp [hlen_q]),
      List.getElem_append_left (by omega : d_y + 1 < q.length),
      ← getLastD_eq_getElem_of_len p_anc hlen_q, hqlast]
  have hcat1 := fwdPaths_concat G hchk hp_inc hqz (j := j) (by omega)
    (by rwa [hqz_prev, hqz_last])
  have hsplit := fwdPaths_split G (i := d_y) (j := j + 1)
    (by simpa [Nat.add_assoc, Nat.add_comm 1 j] using hcat1.1)
  have hq_take : (q ++ q'.tail).take (d_y + 2) = q := List.take_left' hlen_q
  have hq_drop : (q ++ q'.tail).drop d_y = p_y :: q' := by
    have hdrop_q : q.drop d_y = [p_y, y] := by
      apply List.ext_getElem
      · simp [hlen_q]
      · intro idx hi1 hi2
        have hlt2 : idx < 2 := by simpa using hi2
        interval_cases idx
        · simp only [List.getElem_drop, add_zero]
          rw [← List.getD_eq_getElem q p_anc (by omega), hqprev]; rfl
        · rw [List.getElem_drop, ← getLastD_eq_getElem_of_len p_anc hlen_q, hqlast]; rfl
    rw [List.drop_append_of_le_length (by omega : d_y ≤ q.length), hdrop_q]
    cases q' with
    | nil => simp at hlen_q'
    | cons a t =>
      have ha_eq : a = y := Option.some.inj (fwdPaths_props G hq').1
      subst ha_eq; simp
  dsimp only at hsplit
  rw [hq_take, hq_drop, hqprev, hqlast] at hsplit
  refine ⟨hsplit.1, ?_, ?_⟩
  · have hne' : q' ≠ [] := by intro h; rw [h] at hlen_q'; simp at hlen_q'
    rw [List.getLastD_eq_getLast?, List.getLast?_cons_of_ne_nil hne', List.getLastD_eq_getLast?]
    cases h : q'.getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.1 h) hne'
    | some w => rfl
  · rw [List.getD_eq_getElem _ _ (by simp [hlen_q']), List.getElem_cons_succ,
      List.getD_eq_getElem _ _ (by omega)]

lemma fwdSet_step_sub {d R : ℕ} {O I : Finset V} {y p_y z : V} {D_y : ℕ}
    (ha : RegAnchor G d O R I y p_y D_y) (hD2 : 2 ≤ D_y) (hz : z ∈ kidsF G p_y y) :
    fwdSet G y z (D_y - 1) ⊆ fwdSet G p_y y D_y := by
  intro w hw
  unfold fwdSet at hw ⊢; rw [mem_biUnion] at hw ⊢
  obtain ⟨j, hj, hwj⟩ := hw; rw [mem_range] at hj; rw [mem_image] at hwj
  obtain ⟨q', hq', rfl⟩ := hwj
  obtain ⟨hp, hlast, _⟩ := regAnchor_cons_fwdPath G ha hD2 hz hj hq'
  exact ⟨j + 1, mem_range.2 (by omega), mem_image.2 ⟨p_y :: q', hp, hlast⟩⟩

lemma regAnchor_D_eq_of_sub {d R : ℕ} (hd : 2 ≤ d) {O I₁ I₂ : Finset V} {y p_y : V} {D₁ D₂ : ℕ}
    (hsub : I₁ ⊆ I₂) (h1 : RegAnchor G d O R I₁ y p_y D₁) (h2 : RegAnchor G d O R I₂ y p_y D₂)
    (hbdry : ∀ q ∈ SCLarge.fwdPaths G p_y y (D₁ - 1),
      ∀ z ∈ kidsF G (q.getD (D₁ - 1) p_y) (q.getLastD p_y), z ∉ I₂) :
    D₁ = D₂ := by
  induction D₁ generalizing y p_y D₂ with
  | zero => have := h1.1; omega
  | succ n ih =>
    have hne_k : (kidsF G p_y y).Nonempty := Finset.card_pos.1 (by rw [regAnchor_kidsF_card G h1]; omega)
    obtain ⟨z, hz⟩ := hne_k
    have hadj_yz : G.Adj y z := (SimpleGraph.mem_neighborFinset G y z).1 (mem_erase.1 hz).2
    cases n with
    | zero =>
      have hz_out : z ∉ I₂ := hbdry [p_y, y] (fwdPaths_zero_mem G h1.2.2.2.1) z (by simpa using hz)
      have hD2_1 := h2.1
      by_contra hne
      have hD2_2 : 2 ≤ D₂ := by omega
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hint2, _⟩ := id h2
      have hz_in : z ∈ I₂ := hint2 0 (by omega) [p_y, y] (fwdPaths_zero_mem G h1.2.2.2.1) z
        (by simpa using hadj_yz)
      exact hz_out hz_in
    | succ m =>
      have hD1_2 : 2 ≤ m + 2 := by omega
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hint1, _⟩ := id h1
      have hz_in2 : z ∈ I₂ := hsub (hint1 0 (by omega) [p_y, y] (fwdPaths_zero_mem G h1.2.2.2.1) z
        (by simpa using hadj_yz))
      have hD2_2 : 2 ≤ D₂ := by
        have h1' := h2.1
        by_contra hlt
        have hD2e : D₂ = 1 := by omega
        subst hD2e
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsh2⟩ := id h2
        exact hsh2 [p_y, y] (fwdPaths_zero_mem G h2.2.2.2.1) z (by simpa using hz) hz_in2
      have h1' := regAnchor_step G h1 hD1_2 hz
      have h2' := regAnchor_step G h2 hD2_2 hz
      have hbdry' : ∀ q ∈ SCLarge.fwdPaths G y z (m + 1 - 1),
          ∀ w ∈ kidsF G (q.getD (m + 1 - 1) y) (q.getLastD y), w ∉ I₂ := by
        intro q hq w hw
        obtain ⟨hp, hlast, hprev⟩ := regAnchor_cons_fwdPath G h1 hD1_2 hz (by omega) hq
        exact hbdry (p_y :: q) (by simpa [show m + 1 - 1 + 1 = m + 1 by omega] using hp) w
          (by rw [show m + 2 - 1 = m + 1 - 1 + 1 by omega, hprev, hlast]; exact hw)
      have heq := ih (by simpa using h1') h2' hbdry'
      omega

lemma regAnchor_D_unique {d R : ℕ} (hd : 2 ≤ d) {O I : Finset V} {y p_y : V} {D₁ D₂ : ℕ}
    (h1 : RegAnchor G d O R I y p_y D₁) (h2 : RegAnchor G d O R I y p_y D₂) : D₁ = D₂ := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsh1⟩ := id h1
  exact regAnchor_D_eq_of_sub G hd subset_rfl h1 h2 hsh1

lemma regAnchor_desc_step {d R : ℕ} {lamLo M : ℝ} {lam : V → ℝ} {O I : Finset V}
    {r : V} {sp : List V} (hspec : BatchTreeSpec G d lamLo lam O R M I r sp)
    {γ : List V} (hγ : γ ∈ ipath G I r) {k D_k : ℕ} (hk1 : 1 ≤ k) (hk : k < γ.length)
    (ha : RegAnchor G d O R I (γ[k]'hk) (γ[k - 1]'(by omega)) D_k) :
    ∀ m (hm : k + m < γ.length),
      m < D_k ∧ RegAnchor G d O R I (γ[k + m]'hm) (γ[k + m - 1]'(by omega)) (D_k - m) := by
  intro m
  induction m with
  | zero =>
    intro hm
    exact ⟨by have := ha.1; omega, by simpa using ha⟩
  | succ m ih =>
    intro hm
    obtain ⟨hmD, ham⟩ := ih (by omega)
    have hch := ((mem_ipath G).1 hγ).1.2.2
    have hnd := ((mem_ipath G).1 hγ).1.2.1
    have hall := ((mem_ipath G).1 hγ).2
    have hadj : G.Adj (γ[k + m]'(by omega)) (γ[k + m + 1]'hm) :=
      List.isChain_iff_getElem.1 hch (k + m) hm
    have hne : γ[k + m + 1]'hm ≠ γ[k + m - 1]'(by omega) := by
      intro heq
      have hinj := (List.nodup_iff_injective_getElem.1 hnd)
        (a₁ := ⟨k + m + 1, hm⟩) (a₂ := ⟨k + m - 1, by omega⟩) heq
      have : k + m + 1 = k + m - 1 := congrArg Fin.val hinj
      omega
    have hkids : γ[k + m + 1]'hm ∈ kidsF G (γ[k + m - 1]'(by omega)) (γ[k + m]'(by omega)) := by
      unfold kidsF; rw [mem_erase, SimpleGraph.mem_neighborFinset]; exact ⟨hne, hadj⟩
    have hmemI : γ[k + m + 1]'hm ∈ I := hall _ (List.getElem_mem hm)
    have hD2 : 2 ≤ D_k - m := by
      by_contra hlt
      have h1 : D_k - m = 1 := by have := ham.1; omega
      rw [h1] at ham
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsh⟩ := id ham
      exact hsh [γ[k + m - 1]'(by omega), γ[k + m]'(by omega)]
        (fwdPaths_zero_mem G ham.2.2.2.1) _ (by simpa using hkids) hmemI
    have hstep := regAnchor_step G ham hD2 hkids
    refine ⟨by omega, ?_⟩
    have h1 : k + (m + 1) - 1 = k + m := by omega
    have h2 : D_k - m - 1 = D_k - (m + 1) := by omega
    simpa [h1, h2, Nat.add_assoc] using hstep

lemma regAnchor_word_children {d R : ℕ} (hd : 2 ≤ d) (sl : Walks.SlotLabel G d)
    {lamLo M : ℝ} {lam : V → ℝ} {O I : Finset V} {r p_y : V} {D_y : ℕ} {sp : List V}
    (hcrit : ∀ v, v ∉ O → lam v = lamc d)
    (hspec : BatchTreeSpec G d lamLo lam O R M I r sp)
    {γ : List V} (hγ : γ ∈ ipath G I r) (ha : RegAnchor G d O R I (γ.getLastD r) p_y D_y)
    (hr_out : r ∉ fwdSet G p_y (γ.getLastD r) D_y) (σ : V → Bool) :
    let y := γ.getLastD r
    let w := pword G d sl γ
    let S0 := freeS G d sl lam I r σ
    lam (wlab G d sl r w) = lamc d ∧
    (2 ≤ D_y → w ∈ S0 ∧ ∀ z ∈ kidsF G p_y y,
      γ ++ [z] ∈ ipath G I r ∧ pword G d sl (γ ++ [z]) = w ++ [sl.slot y z] ∧
      RegAnchor G d O R I z y (D_y - 1) ∧ r ∉ fwdSet G y z (D_y - 1)) ∧
    (D_y = 1 → (w ∈ S0 ↔ ∀ z ∈ kidsF G p_y y, σ z = false) ∧ ∀ c, w ++ [c] ∉ S0) ∧
    (∀ c, w ++ [c] ∈ S0 → 2 ≤ D_y ∧ ∃ z ∈ kidsF G p_y y,
      c = sl.slot y z ∧ pword G d sl (γ ++ [z]) = w ++ [c]) := by
  dsimp only
  set y := γ.getLastD r with hydef
  set w := pword G d sl γ with hwdef
  set S0 := freeS G d sl lam I r σ with hS0def
  have hne := ne_nil_of_mem_ipath G hγ
  obtain ⟨⟨hhd, hnd, hch⟩, hall⟩ := (mem_ipath G).1 hγ
  have hlab : wlab G d sl r w = y := wlab_pword G d sl hhd hch
  have hlamy : lam y = lamc d := hcrit y (regAnchor_not_mem_O G ha)
  obtain ⟨hlen2, hprev⟩ := regAnchor_parent_on_path G hspec ha hr_out hγ rfl
  have hdl_ne : γ.dropLast ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hkid_not_γ : ∀ z ∈ kidsF G p_y y, z ∉ γ := by
    intro z hz hzm
    have hadj_yz : G.Adj y z := (SimpleGraph.mem_neighborFinset G y z).1 (mem_erase.1 hz).2
    have hz_ne_p : z ≠ p_y := (mem_erase.1 hz).1
    obtain ⟨idx, hidx, hqi⟩ := List.mem_iff_getElem.1 hzm
    have hidx_ne_last : idx ≠ γ.length - 1 := by
      intro heq; subst heq
      have := getLastD_eq_getElem_of_len (q := γ) (n := γ.length - 1) r (by omega)
      rw [← this, ← hydef] at hqi; exact G.ne_of_adj hadj_yz hqi
    have hidx_ne_prev : idx ≠ γ.length - 2 := by
      intro heq; subst heq
      have hdl_len : γ.dropLast.length = γ.length - 1 := by simp
      have h1 : p_y = γ[γ.length - 2]'(by omega) := by
        rw [← hprev, getLastD_eq_getElem_of_len (n := γ.length - 2) r (by omega),
          List.getElem_dropLast (by omega)]
      exact hz_ne_p (hqi.symm.trans h1.symm)
    have hidx_le : idx + 2 < γ.length := by omega
    have hy_not_take : y ∉ γ.take (idx + 1) := by
      intro hm
      obtain ⟨j, hj, hqj⟩ := List.mem_iff_getElem.1 hm
      rw [List.length_take] at hj; rw [List.getElem_take] at hqj
      have hyl : γ[γ.length - 1]'(by omega) = y := (getLastD_eq_getElem_of_len (q := γ) (n := γ.length - 1) r (by omega)).symm
      have hinj := (List.nodup_iff_injective_getElem.1 hnd)
        (a₁ := ⟨j, by omega⟩) (a₂ := ⟨γ.length - 1, by omega⟩) (hqj.trans hyl.symm)
      have : j = γ.length - 1 := congrArg Fin.val hinj
      omega
    have htake_ip : γ.take (idx + 1) ∈ ipath G I r :=
      prefix_mem_ipath G hγ (List.take_prefix _ γ)
        (by intro h; have h1 := congrArg List.length h; rw [List.length_take, Nat.min_eq_left (by omega)] at h1; simp at h1)
    have htake_last : (γ.take (idx + 1)).getLastD r = z := by
      have htl : (γ.take (idx + 1)).length = idx + 1 := by simp [Nat.min_eq_left (by omega : idx + 1 ≤ γ.length)]
      rw [getLastD_eq_getElem_of_len r htl, List.getElem_take]; exact hqi
    have halt_ip : γ.take (idx + 1) ++ [y] ∈ ipath G I r :=
      append_mem_ipath G htake_ip (hall y (getLastD_mem_of_mem_ipath G hγ)) hy_not_take
        (by rw [htake_last]; exact hadj_yz.symm)
    have heq := hspec.tree.uniq _ halt_ip γ hγ (by simp [hydef])
    have := congrArg List.length heq
    simp [Nat.min_eq_left (by omega : idx + 1 ≤ γ.length)] at this; omega
  have hpart2 : 2 ≤ D_y → w ∈ S0 ∧ ∀ z ∈ kidsF G p_y y,
      γ ++ [z] ∈ ipath G I r ∧ pword G d sl (γ ++ [z]) = w ++ [sl.slot y z] ∧
      RegAnchor G d O R I z y (D_y - 1) ∧ r ∉ fwdSet G y z (D_y - 1) := by
    intro hD2
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hint, _⟩ := id ha
    have hw_in : w ∈ S0 := by
      rw [hS0def, mem_freeS_iff]
      refine ⟨γ, hγ, ⟨by rw [← hydef, hlamy]; exact lamc_pos hd, fun z hadj hzout => ?_⟩, rfl⟩
      exact absurd (hint 0 (by omega) [p_y, y] (fwdPaths_zero_mem G ha.2.2.2.1) z
        (by simpa [hydef] using hadj)) hzout
    refine ⟨hw_in, fun z hz => ?_⟩
    have hadj_yz : G.Adj y z := (SimpleGraph.mem_neighborFinset G y z).1 (mem_erase.1 hz).2
    have ha_z := regAnchor_step G ha hD2 hz
    refine ⟨append_mem_ipath G hγ (regAnchor_mem_I G ha_z) (hkid_not_γ z hz) hadj_yz,
      pword_append_singleton G d sl hne r z, ha_z, fun h => hr_out (fwdSet_step_sub G ha hD2 hz h)⟩
  have hpart3 : D_y = 1 → (w ∈ S0 ↔ ∀ z ∈ kidsF G p_y y, σ z = false) ∧ ∀ c, w ++ [c] ∉ S0 := by
    intro hD1
    obtain ⟨_, _, _, hadj_py, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsh⟩ := id ha
    have hw_iff : w ∈ S0 ↔ ∀ z ∈ kidsF G p_y y, σ z = false := by
      rw [hS0def, mem_freeS_iff]
      constructor
      · rintro ⟨γ', hγ', ⟨_, hext⟩, hp'⟩ z hz
        have hγ_eq : γ' = γ := pword_inj G d sl ((mem_ipath G).1 hγ').1.1 hhd
          ((mem_ipath G).1 hγ').1.2.2 hch hp'
        subst hγ_eq
        have hadj_yz : G.Adj y z := (SimpleGraph.mem_neighborFinset G y z).1 (mem_erase.1 hz).2
        have hz_out : z ∉ I := hsh [p_y, y] (by rw [hD1]; exact fwdPaths_zero_mem G hadj_py) z
          (by simpa [hD1] using hz)
        exact hext z hadj_yz hz_out
      · intro hall0
        refine ⟨γ, hγ, ⟨by rw [← hydef, hlamy]; exact lamc_pos hd, fun z hadj hzout => ?_⟩, rfl⟩
        have hne_p : z ≠ p_y := fun heq => hzout (heq ▸ ha.2.2.1)
        exact hall0 z (mem_erase.2 ⟨hne_p, (SimpleGraph.mem_neighborFinset G y z).2 hadj⟩)
    refine ⟨hw_iff, fun c hc => ?_⟩
    obtain ⟨γ₂, hγ₂, hp2, hl2, hlen2', _, _⟩ := freeS_word_path G sl hspec.tree σ hc
    have h2l : 2 ≤ γ₂.length := by simp at hlen2'; omega
    have hdl2_ne : γ₂.dropLast ≠ [] := by
      intro h; have := congrArg List.length h; simp at this; omega
    have hdl2_ip : γ₂.dropLast ∈ ipath G I r :=
      prefix_mem_ipath G hγ₂ (List.dropLast_prefix γ₂) hdl2_ne
    have hdl2_eq : γ₂.dropLast = γ :=
      pword_inj G d sl ((mem_ipath G).1 hdl2_ip).1.1 hhd ((mem_ipath G).1 hdl2_ip).1.2.2 hch
        (by rw [pword_dropLast G d sl h2l, hp2, List.dropLast_concat])
    set z := γ₂.getLastD r with hzdef
    have hne2 := ne_nil_of_mem_ipath G hγ₂
    have hsp2 : γ ++ [z] = γ₂ := by
      have : z = γ₂.getLast hne2 := by
        rw [hzdef, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne2]; rfl
      rw [← hdl2_eq, this, List.dropLast_append_getLast hne2]
    have hch2 := ((mem_ipath G).1 hγ₂).1.2.2
    rw [← hsp2, List.isChain_append] at hch2
    have hadj_yz : G.Adj y z := hch2.2.2 y ((Walks.getLastD_eq_iff hne).1 rfl) z rfl
    have hz_ne_p : z ≠ p_y := by
      have hnd2 := ((mem_ipath G).1 hγ₂).1.2.1
      rw [← hsp2, List.nodup_append] at hnd2
      exact fun h => hnd2.2.2 p_y (hprev ▸ List.dropLast_subset γ (getLastD_mem hdl_ne r))
        z (List.mem_singleton_self z) h.symm
    have hzkids : z ∈ kidsF G p_y y := mem_erase.2 ⟨hz_ne_p, (SimpleGraph.mem_neighborFinset G y z).2 hadj_yz⟩
    exact hsh [p_y, y] (by rw [hD1]; exact fwdPaths_zero_mem G hadj_py) z (by simpa [hD1] using hzkids)
      (getLastD_mem_I G hγ₂)
  refine ⟨by rw [hlab, hlamy], hpart2, hpart3, fun c hc => ?_⟩
  have hD2 : 2 ≤ D_y := by
    have h1 := ha.1
    by_contra hlt
    exact (hpart3 (by omega)).2 c hc
  obtain ⟨γ₂, hγ₂, hp2, hl2, hlen2', _, _⟩ := freeS_word_path G sl hspec.tree σ hc
  have h2l : 2 ≤ γ₂.length := by simp at hlen2'; omega
  have hdl2_ne : γ₂.dropLast ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hdl2_ip : γ₂.dropLast ∈ ipath G I r :=
    prefix_mem_ipath G hγ₂ (List.dropLast_prefix γ₂) hdl2_ne
  have hdl2_eq : γ₂.dropLast = γ :=
    pword_inj G d sl ((mem_ipath G).1 hdl2_ip).1.1 hhd ((mem_ipath G).1 hdl2_ip).1.2.2 hch
      (by rw [pword_dropLast G d sl h2l, hp2, List.dropLast_concat])
  set z := γ₂.getLastD r with hzdef
  have hne2 := ne_nil_of_mem_ipath G hγ₂
  have hsp2 : γ ++ [z] = γ₂ := by
    have : z = γ₂.getLast hne2 := by
      rw [hzdef, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne2]; rfl
    rw [← hdl2_eq, this, List.dropLast_append_getLast hne2]
  have hch2 := ((mem_ipath G).1 hγ₂).1.2.2
  rw [← hsp2, List.isChain_append] at hch2
  have hadj_yz : G.Adj y z := hch2.2.2 y ((Walks.getLastD_eq_iff hne).1 rfl) z rfl
  have hz_ne_p : z ≠ p_y := by
    have hnd2 := ((mem_ipath G).1 hγ₂).1.2.1
    rw [← hsp2, List.nodup_append] at hnd2
    exact fun h => hnd2.2.2 p_y (hprev ▸ List.dropLast_subset γ (getLastD_mem hdl_ne r))
      z (List.mem_singleton_self z) h.symm
  have hzkids : z ∈ kidsF G p_y y := mem_erase.2 ⟨hz_ne_p, (SimpleGraph.mem_neighborFinset G y z).2 hadj_yz⟩
  have hpz : pword G d sl (γ ++ [z]) = w ++ [sl.slot y z] := pword_append_singleton G d sl hne r z
  have hce : sl.slot y z = c := by rw [hsp2, hp2] at hpz; simpa using hpz.symm
  exact ⟨hD2, z, hzkids, hce.symm, by rw [← hce]; exact hpz⟩

/-! ### 5.2 `TruncFull`, Lemma 5A (regular `occMsg`), Lemma 5B (spine `occMsg`), and Master `thetaInf` -/

/-- A truncated subtree `T ⊆ S_base` that retains every word of `S_base` of length `< H`. -/
def TruncFull {α : Type*} (S_base T : Finset (List α)) (H : ℕ) : Prop :=
  T ⊆ S_base ∧ ∀ w ∈ S_base, w.length < H → w ∈ T

lemma truncFull_truncPin {α : Type*} [DecidableEq α] {S_base T_outer : Finset (List α)}
    {l_obs : ℕ} (hT : TruncFull S_base T_outer (l_obs - 1)) {β' : Finset (List α)}
    (hβ' : β' ⊆ SCHeat.level T_outer l_obs) :
    TruncFull S_base (SCHeat.truncPin T_outer l_obs β') (l_obs - 1) := by
  refine ⟨fun w hw => hT.1 (mem_filter.1 (mem_filter.1 hw).1).1, fun w hw hlen => ?_⟩
  simp only [SCHeat.truncPin, mem_filter]
  refine ⟨⟨hT.2 w hw hlen, by omega⟩, fun s hs hdl => ?_⟩
  have hs_len : s.length = l_obs := (mem_filter.1 (hβ' hs)).2
  have := congrArg List.length hdl
  simp [hs_len] at this; omega

lemma inv_sqrt_min_add_one (a b : ℕ) :
    (Real.sqrt ((min a b : ℕ) + 1 : ℝ))⁻¹ ≤
      (Real.sqrt ((a : ℝ) + 1))⁻¹ + (Real.sqrt ((b : ℝ) + 1))⁻¹ := by
  rcases le_total a b with h | h
  · rw [min_eq_left h]; exact le_add_of_nonneg_right (by positivity)
  · rw [min_eq_right h]; exact le_add_of_nonneg_left (by positivity)

lemma pow_le_const_div_sqrt {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ρ ^ n ≤ C / Real.sqrt ((n : ℝ) + 1) := by
  have hρinv : 1 < ρ⁻¹ := one_lt_inv_iff₀.2 ⟨hρ0, hρ1⟩
  obtain ⟨M, hM, hpoly⟩ := poly_le_rpow hρinv 1 (show (0 : ℝ) < 1 by norm_num)
  refine ⟨M, hM.le, fun n => ?_⟩
  have h1 : Real.sqrt ((n : ℝ) + 1) ≤ 1 + (n : ℝ) := by
    have hge : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    calc Real.sqrt ((n : ℝ) + 1) ≤ Real.sqrt (((n : ℝ) + 1) ^ 2) :=
          Real.sqrt_le_sqrt (by nlinarith)
      _ = (n : ℝ) + 1 := Real.sqrt_sq (by linarith)
      _ = 1 + (n : ℝ) := by ring
  have h2 : 1 + (n : ℝ) ≤ M * (ρ⁻¹) ^ (n : ℕ) := by
    have hp := hpoly n
    simpa [Real.rpow_natCast] using hp
  rw [le_div_iff₀ (Real.sqrt_pos.2 (by positivity))]
  have h3 : ρ ^ n * (ρ⁻¹) ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ hρ0.ne', one_pow]
  calc ρ ^ n * Real.sqrt ((n : ℝ) + 1)
      ≤ ρ ^ n * (M * (ρ⁻¹) ^ n) := mul_le_mul_of_nonneg_left (h1.trans h2) (pow_nonneg hρ0.le n)
    _ = M * (ρ ^ n * (ρ⁻¹) ^ n) := by ring
    _ = M := by rw [h3, mul_one]

/-- **Lemma 5A (`occMsg_regAnchor_close`)**: under `TruncFull S_base T H`, a vertex with a
`RegAnchor` of depth `D_y` has `FullCritDepth` of depth `min (H - |u| - 1) (D_y - 2)`. -/
lemma occMsg_regAnchor_fullCrit {d R H : ℕ} (hd : 2 ≤ d) (sl : Walks.SlotLabel G d)
    {lamLo M : ℝ} {lam : V → ℝ} {O I : Finset V} {r p_y : V} {D_y : ℕ} {sp : List V}
    (hcrit : ∀ v, v ∉ O → lam v = lamc d)
    (hspec : BatchTreeSpec G d lamLo lam O R M I r sp)
    (σ : V → Bool) (v_base u : Wd d) {T : Finset (Wd d)}
    (hTF : TruncFull (SCHeat.shiftS (freeS G d sl lam I r σ) v_base) T H)
    {γ : List V} (hγ : γ ∈ ipath G I r) (hpw : pword G d sl γ = v_base ++ u)
    (ha : RegAnchor G d O R I (γ.getLastD r) p_y D_y)
    (hr_out : r ∉ fwdSet G p_y (γ.getLastD r) D_y) :
    FullCritDepth d T (SCHeat.shiftL (fun w => lam (wlab G d sl r w)) v_base) u
      (min (H - u.length - 1) (D_y - 2)) := by
  set S0 := freeS G d sl lam I r σ with hS0def
  set S_base := SCHeat.shiftS S0 v_base with hSbdef
  set h := min (H - u.length - 1) (D_y - 2) with hhdef
  have hrc := regAnchor_word_children G hd sl hcrit hspec hγ ha hr_out σ
  refine ⟨fun hpos => ?_, fun w hw hpref hlen => ?_⟩
  · rw [hhdef] at hpos
    have hD2 : 2 ≤ D_y := by omega
    have hu_lt : u.length < H := by omega
    have huS : u ∈ S_base := by rw [hSbdef, mem_shiftS_iff, ← hpw]; exact (hrc.2.1 hD2).1
    exact hTF.2 u huS hu_lt
  · have hwS0 : v_base ++ w ∈ S0 := (mem_shiftS_iff S0 v_base w).1 (hTF.1 hw)
    obtain ⟨γ_w, hγ_w, hp_w, hlab_w, hlen_w, _, _⟩ := freeS_word_path G sl hspec.tree σ hwS0
    have hγ_len_le : γ.length ≤ γ_w.length := by
      have h1 := pword_length G d sl (ne_nil_of_mem_ipath G hγ)
      have h2 := hpref.length_le
      have h3 := congrArg List.length hpw
      have hγpos := List.length_pos_iff.2 (ne_nil_of_mem_ipath G hγ)
      have hγwpos := List.length_pos_iff.2 (ne_nil_of_mem_ipath G hγ_w)
      rw [h1, List.length_append] at h3
      rw [List.length_append] at hlen_w
      omega
    have hγ_take_eq : γ_w.take γ.length = γ := by
      have hne_t : γ_w.take γ.length ≠ [] := by
        intro hz
        have hL0 := congrArg List.length hz
        have hγpos := List.length_pos_iff.2 (ne_nil_of_mem_ipath G hγ)
        rw [List.length_take, Nat.min_eq_left hγ_len_le, List.length_nil] at hL0
        omega
      have ht_ip : γ_w.take γ.length ∈ ipath G I r :=
        prefix_mem_ipath G hγ_w (List.take_prefix _ _) hne_t
      have ht_pw : pword G d sl (γ_w.take γ.length) = pword G d sl γ := by
        have hγpos := List.length_pos_iff.2 (ne_nil_of_mem_ipath G hγ)
        have h1 : γ.length - 1 < γ_w.length := by omega
        have h2 : γ.length - 1 + 1 = γ.length := by omega
        rw [← h2, ← pword_take G d sl γ_w (γ.length - 1) h1, hp_w, hpw]
        obtain ⟨s, rfl⟩ := hpref
        have hlen_vu : (v_base ++ u).length = γ.length - 1 := by
          rw [← hpw, pword_length G d sl (ne_nil_of_mem_ipath G hγ)]
        rw [← List.append_assoc, ← hlen_vu, List.take_left]
      exact pword_inj G d sl ((mem_ipath G).1 ht_ip).1.1 ((mem_ipath G).1 hγ).1.1
        ((mem_ipath G).1 ht_ip).1.2.2 ((mem_ipath G).1 hγ).1.2.2 ht_pw
    obtain ⟨hγ2, hprev⟩ := regAnchor_parent_on_path G hspec ha hr_out hγ rfl
    set k := γ.length - 1 with hkdef
    have hk_eq : k = v_base.length + u.length := by
      have := congrArg List.length hpw
      rw [pword_length G d sl (ne_nil_of_mem_ipath G hγ), List.length_append] at this; exact this
    have hk_el : γ_w[k]'(by omega) = γ.getLastD r := by
      have h1 : γ_w[k]'(by omega) = (γ_w.take γ.length)[k]'(by rw [List.length_take, Nat.min_eq_left hγ_len_le]; omega) :=
        (List.getElem_take).symm
      simp only [hγ_take_eq] at h1
      rw [h1]
      exact (getLastD_eq_getElem_of_len (q := γ) (n := k) r (by omega)).symm
    have hkm1_el : γ_w[k - 1]'(by omega) = p_y := by
      have hdl_len : γ.dropLast.length = k := by simp [hkdef]
      have h1 : γ[k - 1]'(by omega) = p_y := by
        rw [← hprev, getLastD_eq_getElem_of_len (q := γ.dropLast) (n := k - 1) r (by omega),
          List.getElem_dropLast (by omega)]
      have h2 : γ_w[k - 1]'(by omega) = (γ_w.take γ.length)[k - 1]'(by rw [List.length_take, Nat.min_eq_left hγ_len_le]; omega) :=
        (List.getElem_take).symm
      simp only [hγ_take_eq] at h2
      rw [h2, h1]
    have ha_k : RegAnchor G d O R I (γ_w[k]'(by omega)) (γ_w[k - 1]'(by omega)) D_y := by
      rw [hk_el, hkm1_el]; exact ha
    set m := w.length - u.length with hmdef
    have hkm_eq : k + m = γ_w.length - 1 := by
      have : (v_base ++ w).length = γ_w.length - 1 := hlen_w
      simp at this; have := hpref.length_le; omega
    obtain ⟨_, ha_w⟩ := regAnchor_desc_step G hspec hγ_w (by omega) (by omega) ha_k m (by omega)
    have hyw_eq : γ_w[k + m]'(by omega) = γ_w.getLastD r :=
      (getLastD_eq_getElem_of_len (n := k + m) r (by omega)).symm
    have hp_w_el : γ_w[k + m - 1]'(by omega) = γ_w.dropLast.getLastD r := by
      have hdl_len : γ_w.dropLast.length = k + m := by simp [hkm_eq]
      rw [getLastD_eq_getElem_of_len (n := k + m - 1) r (by omega), List.getElem_dropLast (by omega)]
    rw [hyw_eq, hp_w_el] at ha_w
    have hD_ge3 : 3 ≤ D_y - m := by have := hpref.length_le; rw [hhdef] at hlen; omega
    -- Show `r ∉ fwdSet` for `ha_w` by stepping `fwdSet_step_sub` from `ha` (or noting `r = γ_w[0]`).
    have hr_out_w : r ∉ fwdSet G (γ_w.dropLast.getLastD r) (γ_w.getLastD r) (D_y - m) := by
      suffices ∀ j (hj : k + j < γ_w.length),
          fwdSet G (γ_w[k + j - 1]'(by omega)) (γ_w[k + j]'hj) (D_y - j) ⊆
            fwdSet G p_y (γ.getLastD r) D_y by
        intro hmem; apply hr_out
        have hsub := this m (by omega)
        rw [hyw_eq, hp_w_el] at hsub
        exact hsub hmem
      intro j
      induction j with
      | zero =>
        intro _; simp only [Nat.add_zero, Nat.sub_zero, hk_el, hkm1_el]; exact subset_rfl
      | succ j ih =>
        intro hj
        have hsub1 := ih (by omega)
        obtain ⟨_, haj⟩ := regAnchor_desc_step G hspec hγ_w (by omega) (by omega) ha_k j (by omega)
        obtain ⟨_, haj1⟩ := regAnchor_desc_step G hspec hγ_w (by omega) (by omega) ha_k (j + 1) hj
        have hch_w := ((mem_ipath G).1 hγ_w).1.2.2
        have hnd_w := ((mem_ipath G).1 hγ_w).1.2.1
        have hadj_j : G.Adj (γ_w[k + j]'(by omega)) (γ_w[k + j + 1]'hj) :=
          List.isChain_iff_getElem.1 hch_w (k + j) hj
        have hne_j : γ_w[k + j + 1]'hj ≠ γ_w[k + j - 1]'(by omega) := by
          intro heq
          have hinj := (List.nodup_iff_injective_getElem.1 hnd_w)
            (a₁ := ⟨k + j + 1, hj⟩) (a₂ := ⟨k + j - 1, by omega⟩) heq
          have : k + j + 1 = k + j - 1 := congrArg Fin.val hinj
          omega
        have hkids_j : γ_w[k + j + 1]'hj ∈ kidsF G (γ_w[k + j - 1]'(by omega)) (γ_w[k + j]'(by omega)) :=
          mem_erase.2 ⟨hne_j, (SimpleGraph.mem_neighborFinset G _ _).2 hadj_j⟩
        have hD2_j : 2 ≤ D_y - j := by have := haj1.1; omega
        have hstep := fwdSet_step_sub G haj hD2_j hkids_j
        have h1 : k + (j + 1) - 1 = k + j := by omega
        have h2 : D_y - j - 1 = D_y - (j + 1) := by omega
        simpa [h1, h2, Nat.add_assoc] using hstep.trans hsub1
    have hrc_w := regAnchor_word_children G hd sl hcrit hspec hγ_w ha_w hr_out_w σ
    refine ⟨by change lam (wlab G d sl r (v_base ++ w)) = lamc d; rw [← hp_w]; exact hrc_w.1, ?_⟩
    set yw := γ_w.getLastD r with hywdef
    set pw := γ_w.dropLast.getLastD r with hpwdef
    have hflt_eq : univ.filter (fun c : Fin (d + 1) => w ++ [c] ∈ T) =
        (kidsF G pw yw).image (sl.slot yw) := by
      ext c
      simp only [mem_filter, mem_univ, true_and, mem_image]
      constructor
      · intro hcT
        have hcS0 : v_base ++ w ++ [c] ∈ S0 := by
          rw [List.append_assoc]; exact (mem_shiftS_iff S0 v_base (w ++ [c])).1 (hTF.1 hcT)
        rw [← hp_w] at hcS0
        obtain ⟨_, z, hz, rfl, _⟩ := hrc_w.2.2.2 c hcS0
        exact ⟨z, hz, rfl⟩
      · rintro ⟨z, hz, rfl⟩
        obtain ⟨hγz, hpz, ha_z, hr_z⟩ := (hrc_w.2.1 (by omega)).2 z hz
        have hz_S0 : pword G d sl (γ_w ++ [z]) ∈ S0 :=
          ((regAnchor_word_children G hd sl hcrit hspec hγz (by simpa using ha_z)
            (by simpa using hr_z) σ).2.1 (by omega)).1
        rw [hpz, hp_w, List.append_assoc] at hz_S0
        have hz_Sb : w ++ [sl.slot yw z] ∈ S_base := (mem_shiftS_iff S0 v_base _).2 hz_S0
        exact hTF.2 _ hz_Sb (by simp; have := hpref.length_le; rw [hhdef] at hlen; omega)
    rw [hflt_eq, Finset.card_image_of_injOn (s := kidsF G pw yw) (fun z₁ hz₁ z₂ hz₂ heq =>
      sl.inj ((SimpleGraph.mem_neighborFinset G yw z₁).1 (mem_erase.1 hz₁).2)
        ((SimpleGraph.mem_neighborFinset G yw z₂).1 (mem_erase.1 hz₂).2) heq),
      regAnchor_kidsF_card G ha_w]

end defectBounds

section defectBoundsGlobal

/-- **Lemma 5B (`occMsg_spine_close`)**: under `TruncFull S_base T H` (`4 ≤ R`), spine vertices
with `1 ≤ v_base.length + i`, `i < sp_rem.length`, and `i + 2 ≤ H` satisfy Lemma D(ii). -/
lemma occMsg_spine_close {d : ℕ} (hd : 2 ≤ d) :
    ∃ C_sp : ℝ, 0 ≤ C_sp ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ∀ {R H : ℕ}, 4 ≤ R →
      ∀ (sl : Walks.SlotLabel G d) {lamLo M : ℝ} {lam : V → ℝ} {O I : Finset V} {r : V}
        {sp : List V}, (∀ v, v ∉ O → lam v = lamc d) → 0 < lamLo →
        BatchTreeSpec G d lamLo lam O R M I r sp →
        ∀ (σ : V → Bool) (v_base : Wd d) {T : Finset (Wd d)},
          TruncFull (SCHeat.shiftS (freeS G d sl lam I r σ) v_base) T H →
          v_base <+: pword G d sl sp →
          ∀ i : ℕ, 1 ≤ v_base.length + i → i < (pword G d sl sp).length - v_base.length →
            i + 2 ≤ H →
            |occMsg T (SCHeat.shiftL (fun w => lam (wlab G d sl r w)) v_base)
                (((pword G d sl sp).drop v_base.length).take i) - (d : ℝ)⁻¹| ≤
              C_sp * (1 / Real.sqrt (((H - 1 - i : ℕ) : ℝ)) + 1 / Real.sqrt (R : ℝ) +
                (rhoC d) ^ ((pword G d sl sp).length - v_base.length - i)) := by
  obtain ⟨C_reg, hCreg1, hfull⟩ := occMsg_fullCrit_close (α := Fin (d + 1)) hd
  obtain ⟨C_conv, hCconv0, hconv⟩ := geom_conv_inv_sqrt (rhoC_pos hd) (rhoC_lt_one hd)
  obtain ⟨C_dec, hCdec0, hdec⟩ := pow_le_const_div_sqrt (rhoC_pos hd) (rhoC_lt_one hd)
  have hρpos := rhoC_pos hd
  have hρlt1 := rhoC_lt_one hd
  have hA0 := cs_A0_pos hd
  have hd1 : (1 : ℝ) ≤ (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  set C1 : ℝ := 2 * (am_A0 d * C_dec + ((d : ℝ) - 1) * C_reg * C_conv) with hC1def
  set C2 : ℝ := 2 * (((d : ℝ) - 1) * C_reg * Real.sqrt 2 / (1 - rhoC d)) with hC2def
  set C3 : ℝ := 2 * am_A0 d with hC3def
  refine ⟨max C1 (max C2 C3), by positivity, fun V _ _ G _ {R H} hR sl {lamLo M lam O I r sp} hcrit hlo hspec σ => ?_⟩
  -- Core case: `1 ≤ v_base.length` (direct application of `spine_ang_recur`).
  have hcore : ∀ (H' : ℕ) (v_base : Wd d) (T : Finset (Wd d)),
      1 ≤ v_base.length →
      TruncFull (SCHeat.shiftS (freeS G d sl lam I r σ) v_base) T H' →
      v_base <+: pword G d sl sp →
      ∀ i : ℕ, i < (pword G d sl sp).length - v_base.length → i + 2 ≤ H' →
        |occMsg T (SCHeat.shiftL (fun w => lam (wlab G d sl r w)) v_base)
            (((pword G d sl sp).drop v_base.length).take i) - (d : ℝ)⁻¹| ≤
          max C1 (max C2 C3) * (1 / Real.sqrt (((H' - 1 - i : ℕ) : ℝ)) + 1 / Real.sqrt (R : ℝ) +
            (rhoC d) ^ ((pword G d sl sp).length - v_base.length - i)) := by
    intro H' v_base T hvb1 hTF hpref_sp i hi_lt hi_H
    set S0 := freeS G d sl lam I r σ with hS0def
    set S_base := SCHeat.shiftS S0 v_base with hSbdef
    set lam_base := SCHeat.shiftL (fun w => lam (wlab G d sl r w)) v_base with hlbdef
    set sp_w := pword G d sl sp with hspwdef
    set sp_rem := sp_w.drop v_base.length with hsprdef
    have hsp_ne := ne_nil_of_mem_ipath G hspec.sp_path
    have hspw_len : sp_w.length = sp.length - 1 := pword_length G d sl hsp_ne
    have hspr_len : sp_rem.length = sp_w.length - v_base.length := List.length_drop
    have hv_eq : v_base ++ sp_rem = sp_w := by
      obtain ⟨s, hs⟩ := hpref_sp; simp [hsprdef, ← hs]
    have hlamT : ∀ w ∈ T, 0 ≤ lam_base w ∧ lam_base w ≤ lamc d := fun w hw =>
      freeS_lam_bounds G hd sl hlo hspec.tree σ _ ((mem_shiftS_iff S0 v_base w).1 (hTF.1 hw))
    set m := min (H' - 1) sp_rem.length with hmdef
    set M_side : ℕ → ℝ := fun k =>
      C_reg / Real.sqrt (((H' - 1 - k : ℕ) : ℝ)) + C_reg * Real.sqrt 2 / Real.sqrt (R : ℝ)
    have hM0 : ∀ k, 0 ≤ M_side k := fun k => by unfold M_side; positivity
    have hsp_rec : ∀ k (hk : k < m),
        let w := sp_rem.take k
        let c := sp_rem[k]'(lt_of_lt_of_le hk (min_le_right _ _))
        let Tk := univ.filter (fun j : Fin (d + 1) => w ++ [j] ∈ T)
        w ∈ T ∧ lam_base w = lamc d ∧ (insert c Tk).card = d ∧
        ∀ j ∈ (insert c Tk).erase c,
          |am_ang (1 - occMsg T lam_base (w ++ [j])) - am_y0 d| ≤ M_side k := by
      intro k hk
      dsimp only
      set w := sp_rem.take k with hwdef
      set c := sp_rem[k]'(lt_of_lt_of_le hk (min_le_right _ _)) with hcdef
      set idx := v_base.length + k with hidxdef
      have hidx_lt : idx + 1 < sp.length := by omega
      have hidx1 : 1 ≤ idx := by omega
      obtain ⟨hnotO, hdeg_sp, hside_props⟩ := hspec.sp_props idx hidx_lt
      have hsp_pref_ip : sp.take (idx + 1) ∈ ipath G I r :=
        prefix_mem_ipath G hspec.sp_path (List.take_prefix _ sp)
          (by intro h; have := congrArg List.length h; simp [Nat.min_eq_left (by omega : idx + 1 ≤ sp.length)] at this)
      have hsp_pref_pw : pword G d sl (sp.take (idx + 1)) = v_base ++ w := by
        rw [← pword_take G d sl sp idx (by omega), ← hspwdef, ← hv_eq, hwdef, hidxdef, List.take_append]
        simp
      have hsp_pref_last : (sp.take (idx + 1)).getLastD r = sp[idx]'(by omega) := by
        have hl : (sp.take (idx + 1)).length = idx + 1 := by simp [Nat.min_eq_left (by omega : idx + 1 ≤ sp.length)]
        rw [getLastD_eq_getElem_of_len r hl, List.getElem_take]
      have hlab_w : wlab G d sl r (v_base ++ w) = sp[idx]'(by omega) := by
        rw [← hsp_pref_pw, wlab_pword G d sl ((mem_ipath G).1 hsp_pref_ip).1.1
          ((mem_ipath G).1 hsp_pref_ip).1.2.2, hsp_pref_last]
      have hch_sp := ((mem_ipath G).1 hspec.sp_path).1.2.2
      have hnd_sp := ((mem_ipath G).1 hspec.sp_path).1.2.1
      have hall_sp := ((mem_ipath G).1 hspec.sp_path).2
      have hadj_next : G.Adj (sp[idx]'(by omega)) (sp[idx + 1]'hidx_lt) :=
        List.isChain_iff_getElem.1 hch_sp idx hidx_lt
      have hadj_prev : G.Adj (sp[idx]'(by omega)) (sp[idx - 1]'(by omega)) := by
        have h1 := List.isChain_iff_getElem.1 hch_sp (idx - 1) (by omega)
        have h2 : idx - 1 + 1 = idx := by omega
        simpa [h2] using h1.symm
      have hwS0 : v_base ++ w ∈ S0 := by
        rw [hS0def, mem_freeS_iff]
        refine ⟨sp.take (idx + 1), hsp_pref_ip, ⟨?_, fun z hadj_z hzout => ?_⟩, hsp_pref_pw⟩
        · rw [hsp_pref_last, hcrit _ hnotO]; exact lamc_pos hd
        · rw [hsp_pref_last] at hadj_z
          by_cases h1 : z = sp[idx + 1]'hidx_lt
          · exact absurd (h1 ▸ hall_sp _ (List.getElem_mem hidx_lt)) hzout
          · by_cases h2 : z = sp[idx - 1]'(by omega)
            · exact absurd (h2 ▸ hall_sp _ (List.getElem_mem (by omega))) hzout
            · exact absurd (hside_props z hadj_z h1 (Or.inr h2)).1 hzout
      have hwT : w ∈ T := hTF.2 w ((mem_shiftS_iff S0 v_base w).2 hwS0) (by simp [hwdef]; omega)
      have hwlam : lam_base w = lamc d := by
        change lam (wlab G d sl r (v_base ++ w)) = lamc d; rw [hlab_w]; exact hcrit _ hnotO
      have hc_eq : c = sl.slot (sp[idx]'(by omega)) (sp[idx + 1]'hidx_lt) := by
        have h1 : (v_base ++ sp_rem)[idx]'(by rw [hv_eq, hspw_len]; omega) = c := by
          rw [List.getElem_append_right (by omega : v_base.length ≤ idx)]
          simp [hcdef, hidxdef]
        have h2 : sp_w[idx]'(by omega) = sl.slot (sp[idx]'(by omega)) (sp[idx + 1]'hidx_lt) := by
          have htk := pword_take G d sl sp (idx + 1) hidx_lt
          have hsp_t : sp.take (idx + 2) = sp.take (idx + 1) ++ [sp[idx + 1]'hidx_lt] :=
            List.take_succ_eq_append_getElem hidx_lt
          have hp_t : pword G d sl (sp.take (idx + 2)) =
              pword G d sl (sp.take (idx + 1)) ++ [sl.slot (sp[idx]'(by omega)) (sp[idx + 1]'hidx_lt)] := by
            rw [hsp_t, pword_append_singleton G d sl (ne_nil_of_mem_ipath G hsp_pref_ip) r, hsp_pref_last]
          have htk2 : sp_w.take (idx + 1) = sp_w.take idx ++ [sp_w[idx]'(by omega)] :=
            List.take_succ_eq_append_getElem (by omega)
          have htk0 : sp_w.take idx = pword G d sl (sp.take (idx + 1)) := by
            rw [hspwdef]; exact pword_take G d sl sp idx (by omega)
          rw [← hspwdef, htk2, htk0, show idx + 1 + 1 = idx + 2 by omega, hp_t] at htk
          simpa using htk
        have h1' : sp_w[idx]'(by omega) = c := by simpa [hv_eq] using h1
        rw [← h1', h2]
      set Kside := ((G.neighborFinset (sp[idx]'(by omega))).erase (sp[idx - 1]'(by omega))).erase
        (sp[idx + 1]'hidx_lt) with hKsdef
      have hprev_ne_next : sp[idx - 1]'(by omega) ≠ sp[idx + 1]'hidx_lt := by
        intro heq
        have hinj := (List.nodup_iff_injective_getElem.1 hnd_sp)
          (a₁ := ⟨idx - 1, by omega⟩) (a₂ := ⟨idx + 1, hidx_lt⟩) heq
        have : idx - 1 = idx + 1 := congrArg Fin.val hinj
        omega
      have hKs_card : Kside.card = d - 1 := by
        rw [hKsdef, card_erase_of_mem (mem_erase.2 ⟨hprev_ne_next.symm,
          (SimpleGraph.mem_neighborFinset G _ _).2 hadj_next⟩),
          card_erase_of_mem ((SimpleGraph.mem_neighborFinset G _ _).2 hadj_prev),
          SimpleGraph.card_neighborFinset_eq_degree, hdeg_sp]
        omega
      have hU_eq : insert c (univ.filter (fun j : Fin (d + 1) => w ++ [j] ∈ T)) =
          insert c (Kside.image (sl.slot (sp[idx]'(by omega)))) := by
        ext j
        simp only [mem_insert, mem_filter, mem_univ, true_and, mem_image]
        constructor
        · rintro (rfl | hjT)
          · exact Or.inl rfl
          · have hjS0 : v_base ++ w ++ [j] ∈ S0 := by
              rw [List.append_assoc]; exact (mem_shiftS_iff S0 v_base _).1 (hTF.1 hjT)
            obtain ⟨γ₂, hγ₂, hp2, hl2, hlen2', _, _⟩ := freeS_word_path G sl hspec.tree σ hjS0
            have h2l : 2 ≤ γ₂.length := by simp at hlen2'; omega
            have hdl2_ne : γ₂.dropLast ≠ [] := by
              intro h; have := congrArg List.length h; simp at this; omega
            have hdl2_ip : γ₂.dropLast ∈ ipath G I r :=
              prefix_mem_ipath G hγ₂ (List.dropLast_prefix γ₂) hdl2_ne
            have hdl2_eq : γ₂.dropLast = sp.take (idx + 1) :=
              pword_inj G d sl ((mem_ipath G).1 hdl2_ip).1.1 ((mem_ipath G).1 hsp_pref_ip).1.1
                ((mem_ipath G).1 hdl2_ip).1.2.2 ((mem_ipath G).1 hsp_pref_ip).1.2.2
                (by rw [pword_dropLast G d sl h2l, hp2, List.dropLast_concat, hsp_pref_pw])
            set z := γ₂.getLastD r with hzdef
            have hne2 := ne_nil_of_mem_ipath G hγ₂
            have hsp2 : sp.take (idx + 1) ++ [z] = γ₂ := by
              have : z = γ₂.getLast hne2 := by
                rw [hzdef, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne2]; rfl
              rw [← hdl2_eq, this, List.dropLast_append_getLast hne2]
            have hch2 := ((mem_ipath G).1 hγ₂).1.2.2
            rw [← hsp2, List.isChain_append] at hch2
            have hadj_yz : G.Adj (sp[idx]'(by omega)) z := by
              rw [← hsp_pref_last]
              exact hch2.2.2 _ ((Walks.getLastD_eq_iff (ne_nil_of_mem_ipath G hsp_pref_ip)).1 rfl) z rfl
            have hz_ne_prev : z ≠ sp[idx - 1]'(by omega) := by
              have hnd2 := ((mem_ipath G).1 hγ₂).1.2.1
              rw [← hsp2, List.nodup_append] at hnd2
              have hpm : sp[idx - 1]'(by omega) ∈ sp.take (idx + 1) := by
                have : (sp.take (idx + 1))[idx - 1]'(by rw [List.length_take, Nat.min_eq_left (by omega : idx + 1 ≤ sp.length)]; omega) =
                    sp[idx - 1]'(by omega) := List.getElem_take
                rw [← this]; exact List.getElem_mem _
              intro h; exact hnd2.2.2 _ hpm z (List.mem_singleton_self z) h.symm
            have hj_slot : j = sl.slot (sp[idx]'(by omega)) z := by
              have h1 := pword_append_singleton G d sl (ne_nil_of_mem_ipath G hsp_pref_ip) r z
              rw [hsp2, hp2, hsp_pref_pw, hsp_pref_last] at h1
              simpa using h1
            by_cases hz_next : z = sp[idx + 1]'hidx_lt
            · left; rw [hj_slot, hz_next, hc_eq]
            · right; exact ⟨z, mem_erase.2 ⟨hz_next, mem_erase.2 ⟨hz_ne_prev,
                (SimpleGraph.mem_neighborFinset G _ _).2 hadj_yz⟩⟩, hj_slot.symm⟩
        · rintro (rfl | ⟨z, hzKs, rfl⟩)
          · exact Or.inl rfl
          · right
            have hz_ne_next : z ≠ sp[idx + 1]'hidx_lt := (mem_erase.1 hzKs).1
            have hz_ne_prev : z ≠ sp[idx - 1]'(by omega) := (mem_erase.1 (mem_erase.1 hzKs).2).1
            have hadj_z : G.Adj (sp[idx]'(by omega)) z :=
              (SimpleGraph.mem_neighborFinset G _ _).1 (mem_erase.1 (mem_erase.1 hzKs).2).2
            obtain ⟨hzI, hz_not_sp, D_z, hDzR, ha_z, hsp_out⟩ := hside_props z hadj_z hz_ne_next (Or.inr hz_ne_prev)
            have hz_not_take : z ∉ sp.take (idx + 1) := fun hm => hz_not_sp (List.mem_of_mem_take hm)
            have hγz : sp.take (idx + 1) ++ [z] ∈ ipath G I r :=
              append_mem_ipath G hsp_pref_ip hzI hz_not_take (by rw [hsp_pref_last]; exact hadj_z)
            have hr_out_z : r ∉ fwdSet G (sp[idx]'(by omega)) z D_z :=
              hsp_out r (List.mem_of_head? ((mem_ipath G).1 hspec.sp_path).1.1)
            have hz_S0 : pword G d sl (sp.take (idx + 1) ++ [z]) ∈ S0 :=
              ((regAnchor_word_children G hd sl hcrit hspec hγz (by simpa using ha_z)
                (by simpa using hr_out_z) σ).2.1 (by omega)).1
            rw [pword_append_singleton G d sl (ne_nil_of_mem_ipath G hsp_pref_ip) r z,
              hsp_pref_pw, hsp_pref_last, List.append_assoc] at hz_S0
            exact hTF.2 _ ((mem_shiftS_iff S0 v_base _).2 hz_S0) (by simp [hwdef]; omega)
      have hc_not_img : c ∉ Kside.image (sl.slot (sp[idx]'(by omega))) := by
        intro hm; obtain ⟨z, hzKs, hslot⟩ := mem_image.1 hm
        have hadj_z : G.Adj (sp[idx]'(by omega)) z :=
          (SimpleGraph.mem_neighborFinset G _ _).1 (mem_erase.1 (mem_erase.1 hzKs).2).2
        exact (mem_erase.1 hzKs).1 (sl.inj hadj_z hadj_next (hslot.trans hc_eq))
      have hcard_U : (insert c (univ.filter (fun j : Fin (d + 1) => w ++ [j] ∈ T))).card = d := by
        rw [hU_eq, card_insert_of_notMem hc_not_img,
          Finset.card_image_of_injOn (fun z₁ hz₁ z₂ hz₂ heq =>
            sl.inj ((SimpleGraph.mem_neighborFinset G _ _).1 (mem_erase.1 (mem_erase.1 hz₁).2).2)
              ((SimpleGraph.mem_neighborFinset G _ _).1 (mem_erase.1 (mem_erase.1 hz₂).2).2) heq),
          hKs_card]
        omega
      refine ⟨hwT, hwlam, hcard_U, fun j hj => ?_⟩
      rw [hU_eq, Finset.erase_insert hc_not_img, mem_image] at hj
      obtain ⟨z, hzKs, rfl⟩ := hj
      have hz_ne_next : z ≠ sp[idx + 1]'hidx_lt := (mem_erase.1 hzKs).1
      have hz_ne_prev : z ≠ sp[idx - 1]'(by omega) := (mem_erase.1 (mem_erase.1 hzKs).2).1
      have hadj_z : G.Adj (sp[idx]'(by omega)) z :=
        (SimpleGraph.mem_neighborFinset G _ _).1 (mem_erase.1 (mem_erase.1 hzKs).2).2
      obtain ⟨hzI, hz_not_sp, D_z, hDzR, ha_z, hsp_out⟩ := hside_props z hadj_z hz_ne_next (Or.inr hz_ne_prev)
      have hγz : sp.take (idx + 1) ++ [z] ∈ ipath G I r :=
        append_mem_ipath G hsp_pref_ip hzI (fun hm => hz_not_sp (List.mem_of_mem_take hm))
          (by rw [hsp_pref_last]; exact hadj_z)
      have hpz : pword G d sl (sp.take (idx + 1) ++ [z]) = v_base ++ (w ++ [sl.slot (sp[idx]'(by omega)) z]) := by
        rw [pword_append_singleton G d sl (ne_nil_of_mem_ipath G hsp_pref_ip) r z,
          hsp_pref_pw, hsp_pref_last, List.append_assoc]
      have hr_out_z : r ∉ fwdSet G (sp[idx]'(by omega)) z D_z :=
        hsp_out r (List.mem_of_head? ((mem_ipath G).1 hspec.sp_path).1.1)
      have hfc := occMsg_regAnchor_fullCrit G hd sl hcrit hspec σ v_base
        (w ++ [sl.slot (sp[idx]'(by omega)) z]) hTF hγz hpz (by simpa using ha_z) (by simpa using hr_out_z)
      have hclose := (hfull T lam_base hlamT (w ++ [sl.slot (sp[idx]'(by omega)) z]) _ hfc).1
      have hlen_wc : (w ++ [sl.slot (sp[idx]'(by omega)) z]).length = k + 1 := by
        simp [hwdef, Nat.min_eq_left (by omega : k ≤ sp_rem.length)]
      rw [hlen_wc] at hclose
      have h1_le : min (H' - (k + 1) - 1) (R - 2) ≤ min (H' - (k + 1) - 1) (D_z - 2) :=
        min_le_min le_rfl (by omega)
      have hsq_R : (R : ℝ) / 2 ≤ ((R - 2 : ℕ) : ℝ) + 1 := by
        have : (4 : ℝ) ≤ R := by exact_mod_cast hR
        have hsub : ((R - 2 : ℕ) : ℝ) = (R : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
        linarith
      have hinv_R : (Real.sqrt (((R - 2 : ℕ) : ℝ) + 1))⁻¹ ≤ Real.sqrt 2 / Real.sqrt (R : ℝ) := by
        have hRpos : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
        have hsq : Real.sqrt (R : ℝ) / Real.sqrt 2 ≤ Real.sqrt (((R - 2 : ℕ) : ℝ) + 1) := by
          rw [← Real.sqrt_div hRpos.le]; exact Real.sqrt_le_sqrt hsq_R
        rw [inv_le_comm₀ (Real.sqrt_pos.2 (by positivity)) (by positivity)]
        simpa [one_div, inv_div] using hsq
      have hH_eq : ((H' - (k + 1) - 1 : ℕ) : ℝ) + 1 = ((H' - 1 - k : ℕ) : ℝ) := by
        have : H' - (k + 1) - 1 + 1 = H' - 1 - k := by omega
        exact_mod_cast this
      calc |am_ang (1 - occMsg T lam_base (w ++ [sl.slot (sp[idx]'(by omega)) z])) - am_y0 d|
          ≤ C_reg / Real.sqrt (((min (H' - (k + 1) - 1) (D_z - 2) : ℕ) : ℝ) + 1) := hclose
        _ ≤ C_reg / Real.sqrt (((min (H' - (k + 1) - 1) (R - 2) : ℕ) : ℝ) + 1) := by
            gcongr
        _ = C_reg * (Real.sqrt (((min (H' - (k + 1) - 1) (R - 2) : ℕ) : ℝ) + 1))⁻¹ := div_eq_mul_inv _ _
        _ ≤ C_reg * ((Real.sqrt (((H' - (k + 1) - 1 : ℕ) : ℝ) + 1))⁻¹ +
              (Real.sqrt (((R - 2 : ℕ) : ℝ) + 1))⁻¹) :=
            mul_le_mul_of_nonneg_left (inv_sqrt_min_add_one _ _) (by linarith)
        _ ≤ C_reg * ((Real.sqrt (((H' - 1 - k : ℕ) : ℝ)))⁻¹ + Real.sqrt 2 / Real.sqrt (R : ℝ)) := by
            rw [hH_eq]; gcongr
        _ = M_side k := by unfold M_side; ring
    have hang := spine_ang_recur hd T lam_base hlamT sp_rem m (min_le_right _ _) M_side hM0 hsp_rec
      i (by omega)
    have hocc := (occMsg_sub_inv_le_ang hd T lam_base hlamT (sp_rem.take i)).trans
      (mul_le_mul_of_nonneg_left hang (by norm_num : (0 : ℝ) ≤ 2))
    -- Bound the three pieces of `hang`.
    have hpow_split : (rhoC d) ^ (m - i) ≤
        (rhoC d) ^ (H' - 1 - i) + (rhoC d) ^ (sp_rem.length - i) := by
      rcases le_total (H' - 1) sp_rem.length with hle | hle
      · rw [hmdef, min_eq_left hle]; exact le_add_of_nonneg_right (pow_nonneg hρpos.le _)
      · rw [hmdef, min_eq_right hle]; exact le_add_of_nonneg_left (pow_nonneg hρpos.le _)
    have hpow_H : (rhoC d) ^ (H' - 1 - i) ≤ C_dec / Real.sqrt (((H' - 1 - i : ℕ) : ℝ)) := by
      have h1 := hdec (H' - 1 - i)
      refine h1.trans (div_le_div_of_nonneg_left hCdec0 (Real.sqrt_pos.2 (by exact_mod_cast (show 0 < H' - 1 - i by omega))) ?_)
      exact Real.sqrt_le_sqrt (by linarith)
    have hsum_split : ∑ k ∈ range (m - i), (rhoC d) ^ k * M_side (i + k) =
        C_reg * (∑ k ∈ range (m - i), (rhoC d) ^ k / Real.sqrt (((H' - 1 - i - k : ℕ) : ℝ))) +
        (C_reg * Real.sqrt 2 / Real.sqrt (R : ℝ)) * ∑ k ∈ range (m - i), (rhoC d) ^ k := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun k _ => ?_
      unfold M_side
      have hsub : H' - 1 - (i + k) = H' - 1 - i - k := by omega
      rw [hsub]; ring
    have hconv_term : ∑ k ∈ range (m - i), (rhoC d) ^ k / Real.sqrt (((H' - 1 - i - k : ℕ) : ℝ)) ≤
        C_conv / Real.sqrt (((H' - 1 - i : ℕ) : ℝ)) := by
      have hsub_r : range (m - i) ⊆ range (H' - 1 - i) := range_mono (by omega)
      calc ∑ k ∈ range (m - i), (rhoC d) ^ k / Real.sqrt (((H' - 1 - i - k : ℕ) : ℝ))
          ≤ ∑ k ∈ range (H' - 1 - i), (rhoC d) ^ k / Real.sqrt (((H' - 1 - i - k : ℕ) : ℝ)) :=
            sum_le_sum_of_subset_of_nonneg hsub_r (fun _ _ _ => by positivity)
        _ ≤ C_conv / Real.sqrt (((H' - 1 - i : ℕ) : ℝ)) := hconv (H' - 1 - i) (by omega)
    have hgeom_term : ∑ k ∈ range (m - i), (rhoC d) ^ k ≤ (1 - rhoC d)⁻¹ :=
      geom_sum_le_inv hρpos.le hρlt1 _
    have hA_le : am_A0 d * (rhoC d) ^ (m - i) ≤
        am_A0 d * C_dec / Real.sqrt (((H' - 1 - i : ℕ) : ℝ)) +
        am_A0 d * (rhoC d) ^ (sp_rem.length - i) := by
      calc am_A0 d * (rhoC d) ^ (m - i)
          ≤ am_A0 d * ((rhoC d) ^ (H' - 1 - i) + (rhoC d) ^ (sp_rem.length - i)) :=
            mul_le_mul_of_nonneg_left hpow_split hA0.le
        _ ≤ am_A0 d * (C_dec / Real.sqrt (((H' - 1 - i : ℕ) : ℝ)) + (rhoC d) ^ (sp_rem.length - i)) := by
            gcongr
        _ = _ := by ring
    have hmain : 2 * ((rhoC d) ^ (m - i) * am_A0 d +
          ((d : ℝ) - 1) * ∑ k ∈ range (m - i), (rhoC d) ^ k * M_side (i + k)) ≤
        C1 * (1 / Real.sqrt (((H' - 1 - i : ℕ) : ℝ))) + C2 * (1 / Real.sqrt (R : ℝ)) +
          C3 * (rhoC d) ^ (sp_rem.length - i) := by
      rw [hsum_split]
      have h1 : ((d : ℝ) - 1) * (C_reg * ∑ k ∈ range (m - i), (rhoC d) ^ k / Real.sqrt (((H' - 1 - i - k : ℕ) : ℝ))) ≤
          ((d : ℝ) - 1) * C_reg * (C_conv / Real.sqrt (((H' - 1 - i : ℕ) : ℝ))) := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hconv_term (by positivity)
      have h2 : ((d : ℝ) - 1) * ((C_reg * Real.sqrt 2 / Real.sqrt (R : ℝ)) * ∑ k ∈ range (m - i), (rhoC d) ^ k) ≤
          ((d : ℝ) - 1) * (C_reg * Real.sqrt 2 / Real.sqrt (R : ℝ)) * (1 - rhoC d)⁻¹ := by
        rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hgeom_term (by positivity)
      have hrw1 : C1 * (1 / Real.sqrt (((H' - 1 - i : ℕ) : ℝ))) =
          2 * (am_A0 d * C_dec / Real.sqrt (((H' - 1 - i : ℕ) : ℝ)) +
            ((d : ℝ) - 1) * C_reg * (C_conv / Real.sqrt (((H' - 1 - i : ℕ) : ℝ)))) := by
        rw [hC1def]; ring
      have hrw2 : C2 * (1 / Real.sqrt (R : ℝ)) =
          2 * (((d : ℝ) - 1) * (C_reg * Real.sqrt 2 / Real.sqrt (R : ℝ)) * (1 - rhoC d)⁻¹) := by
        rw [hC2def]; ring
      have hrw3 : C3 * (rhoC d) ^ (sp_rem.length - i) = 2 * (am_A0 d * (rhoC d) ^ (sp_rem.length - i)) := by
        rw [hC3def]; ring
      rw [hrw1, hrw2, hrw3]
      linarith
    have hmax : C1 * (1 / Real.sqrt (((H' - 1 - i : ℕ) : ℝ))) + C2 * (1 / Real.sqrt (R : ℝ)) +
          C3 * (rhoC d) ^ (sp_rem.length - i) ≤
        max C1 (max C2 C3) * (1 / Real.sqrt (((H' - 1 - i : ℕ) : ℝ)) + 1 / Real.sqrt (R : ℝ) +
          (rhoC d) ^ (sp_rem.length - i)) := by
      have hm1 : C1 ≤ max C1 (max C2 C3) := le_max_left _ _
      have hm2 : C2 ≤ max C1 (max C2 C3) := (le_max_left _ _).trans (le_max_right _ _)
      have hm3 : C3 ≤ max C1 (max C2 C3) := (le_max_right _ _).trans (le_max_right _ _)
      nlinarith [show (0 : ℝ) ≤ 1 / Real.sqrt (((H' - 1 - i : ℕ) : ℝ)) by positivity,
        show (0 : ℝ) ≤ 1 / Real.sqrt (R : ℝ) by positivity, pow_nonneg hρpos.le (sp_rem.length - i)]
    exact (hocc.trans hmain).trans (by simpa [hspr_len] using hmax)
  -- Dispatch `v_base.length ≥ 1` vs `v_base = []` (1-step shift by `sp_w[0]`).
  intro v_base T hTF hpref_sp i h1 hi_lt hi_H
  by_cases hvb : 1 ≤ v_base.length
  · exact hcore H v_base T hvb hTF hpref_sp i hi_lt hi_H
  · have hvb0 : v_base = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hvb0
    simp only [List.length_nil, zero_add, Nat.sub_zero, List.drop_zero] at h1 hi_lt ⊢
    set sp_w := pword G d sl sp with hspwdef
    let c0 := sp_w[0]'(by omega)
    have hc0_pref : [c0] <+: sp_w := by
      cases h : sp_w with
      | nil => rw [h] at hi_lt; simp at hi_lt
      | cons a t => exact ⟨t, by simp [c0, h]⟩
    have hTF' : TruncFull (SCHeat.shiftS (freeS G d sl lam I r σ) [c0]) (SCHeat.shiftS T [c0]) (H - 1) := by
      refine ⟨fun w hw => ?_, fun w hw hlen => ?_⟩
      · rw [mem_shiftS_iff] at hw ⊢
        have := hTF.1 hw; rwa [SCHeat.shiftS_nil] at this
      · rw [mem_shiftS_iff] at hw ⊢
        exact hTF.2 (c0 :: w) (by rwa [SCHeat.shiftS_nil]) (by simp; omega)
    have hreroot := (SCHeat.reroot T (fun w => lam (wlab G d sl r w)) [c0]).2.2.1
      ((sp_w.drop 1).take (i - 1))
    have htake_eq : [c0] ++ (sp_w.drop 1).take (i - 1) = sp_w.take i := by
      cases h : sp_w with
      | nil => rw [h] at hi_lt; simp at hi_lt
      | cons a t =>
        have ha : c0 = a := by simp [c0, h]
        cases i with
        | zero => omega
        | succ i' => simp [ha]
    have hlam_eq : SCHeat.shiftL (SCHeat.shiftL (fun w => lam (wlab G d sl r w)) []) [c0] =
        SCHeat.shiftL (fun w => lam (wlab G d sl r w)) [c0] := rfl
    have hres := hcore (H - 1) [c0] (SCHeat.shiftS T [c0]) (by simp) hTF' hc0_pref (i - 1)
      (by simp; omega) (by omega)
    rw [SCHeat.shiftL_nil]
    have heq_msg : occMsg T (fun w => lam (wlab G d sl r w)) (sp_w.take i) =
        occMsg (SCHeat.shiftS T [c0]) (SCHeat.shiftL (fun w => lam (wlab G d sl r w)) [c0])
          ((sp_w.drop 1).take (i - 1)) := by
      rw [← htake_eq]; exact hreroot
    rw [heq_msg]
    have hidx1 : H - 1 - 1 - (i - 1) = H - 1 - i := by omega
    have hidx2 : sp_w.length - 1 - (i - 1) = sp_w.length - i := by omega
    simpa [hidx1, hidx2] using hres

/-- **Master `thetaInf` bound** (`C3-overlap.md` Lemma D(i)–(ii)): uniform `d`-only constant `C_D`
bounding `thetaInf d T_outer lam_base l_obs (w_end.take t)` for every good position `t`. -/
lemma thetaInf_batch_bound {d : ℕ} (hd : 2 ≤ d) :
    ∃ C_D : ℝ, 0 ≤ C_D ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ∀ {R : ℕ}, 4 ≤ R →
      ∀ (sl : Walks.SlotLabel G d) {lamLo M : ℝ} {lam : V → ℝ} {O I : Finset V} {r : V}
        {sp : List V}, (∀ v, v ∉ O → lam v = lamc d) → 0 < lamLo →
        BatchTreeSpec G d lamLo lam O R M I r sp →
        ∀ (σ : V → Bool) (v_base : Wd d) {T_outer : Finset (Wd d)} {l_obs : ℕ},
          TruncFull (SCHeat.shiftS (freeS G d sl lam I r σ) v_base) T_outer (l_obs - 1) →
          ∀ (w_end : Wd d), w_end ∈ SCHeat.shiftS (freeS G d sl lam I r σ) v_base →
            l_obs ≤ w_end.length →
            let e_sp := (pword G d sl sp).length - v_base.length
            ∀ t : ℕ, t + 4 ≤ l_obs → 1 ≤ v_base.length + t → t ≠ e_sp → t + 1 ≠ e_sp →
              SCHeat.thetaInf d T_outer (SCHeat.shiftL (fun w => lam (wlab G d sl r w)) v_base)
                l_obs (w_end.take t) ≤
                C_D * (1 / Real.sqrt (((l_obs - t - 2 : ℕ) : ℝ)) + 1 / Real.sqrt (R : ℝ) +
                  if v_base <+: pword G d sl sp ∧ t < e_sp then (rhoC d) ^ (e_sp - t) else 0) := by
  obtain ⟨C_reg, hCreg1, hfull⟩ := occMsg_fullCrit_close (α := Fin (d + 1)) hd
  obtain ⟨C_sp, hCsp0, hspine⟩ := occMsg_spine_close hd
  have hρpos := rhoC_pos hd
  have hρlt1 := rhoC_lt_one hd
  set C_D : ℝ := max (2 * C_reg * Real.sqrt 2) (C_sp * max (Real.sqrt 2) (rhoC d)⁻¹) with hCDdef
  refine ⟨C_D, by positivity, fun V _ _ G _ {R} hR sl {lamLo M lam O I r sp} hcrit hlo hspec σ v_base
      {T_outer l_obs} hTF w_end hwend hl_le t ht4 ht1 hne1 hne2 => ?_⟩
  set S0 := freeS G d sl lam I r σ with hS0def
  set S_base := SCHeat.shiftS S0 v_base with hSbdef
  set lam_base := SCHeat.shiftL (fun w => lam (wlab G d sl r w)) v_base with hlbdef
  set sp_w := pword G d sl sp with hspwdef
  set e_sp := sp_w.length - v_base.length with hespdef
  set RHS : ℝ := C_D * (1 / Real.sqrt (((l_obs - t - 2 : ℕ) : ℝ)) + 1 / Real.sqrt (R : ℝ) +
    if v_base <+: sp_w ∧ t < e_sp then (rhoC d) ^ (e_sp - t) else 0) with hRHSdef
  have hwend_S0 : v_base ++ w_end ∈ S0 := (mem_shiftS_iff S0 v_base w_end).1 hwend
  obtain ⟨γ_end, hγ_end, hp_end, _, hlen_end, _, _⟩ := freeS_word_path G sl hspec.tree σ hwend_S0
  have hlen_ge : v_base.length + l_obs < γ_end.length := by
    have h1 := congrArg List.length hp_end
    rw [pword_length G d sl (ne_nil_of_mem_ipath G hγ_end), List.length_append] at h1
    have hne := ne_nil_of_mem_ipath G hγ_end
    have := List.length_pos_iff.2 hne
    omega
  -- Helper: bound `|occMsg T lam_base u' - 1/d| ≤ RHS` for ANY `T` with `TruncFull S_base T (l_obs - 1)`
  -- and ANY `u' ∈ insert (w_end.take t) (kids T_outer (w_end.take t))`.
  have hbound_T : ∀ (T : Finset (Wd d)), TruncFull S_base T (l_obs - 1) →
      ∀ u' ∈ insert (w_end.take t) (SCHeat.kids T_outer (w_end.take t)),
        |occMsg T lam_base u' - (d : ℝ)⁻¹| ≤ RHS := by
    intro T hTFT u' hu'
    have hlamT : ∀ w ∈ T, 0 ≤ lam_base w ∧ lam_base w ≤ lamc d := fun w hw =>
      freeS_lam_bounds G hd sl hlo hspec.tree σ _ ((mem_shiftS_iff S0 v_base w).1 (hTFT.1 hw))
    -- Extract path `γ' ∈ ipath G I r` with `pword γ' = v_base ++ u'` and `u'.length ∈ {t, t + 1}`.
    have hγ'_ex : ∃ γ' ∈ ipath G I r, pword G d sl γ' = v_base ++ u' ∧
        (u' = w_end.take t ∨ ∃ c, u' = w_end.take t ++ [c]) := by
      rcases mem_insert.1 hu' with rfl | hkid
      · refine ⟨γ_end.take (v_base.length + t + 1), prefix_mem_ipath G hγ_end (List.take_prefix _ _)
          (by intro h; have := congrArg List.length h; simp [Nat.min_eq_left (by omega : v_base.length + t + 1 ≤ γ_end.length)] at this),
          ?_, Or.inl rfl⟩
        rw [← pword_take G d sl γ_end (v_base.length + t) (by omega), hp_end, List.take_append]; simp
      · obtain ⟨c, hc, rfl⟩ := mem_image.1 hkid
        have hcT : w_end.take t ++ [c] ∈ T_outer := (mem_filter.1 hc).2
        have hcS0 : v_base ++ (w_end.take t ++ [c]) ∈ S0 := (mem_shiftS_iff S0 v_base _).1 (hTF.1 hcT)
        obtain ⟨γ', hγ', hp', _, _, _, _⟩ := freeS_word_path G sl hspec.tree σ hcS0
        exact ⟨γ', hγ', hp', Or.inr ⟨c, rfl⟩⟩
    obtain ⟨γ', hγ', hp', hu'_form⟩ := hγ'_ex
    have hu'_len : u'.length = t ∨ u'.length = t + 1 := by
      rcases hu'_form with rfl | ⟨c, rfl⟩
      · left; simp [Nat.min_eq_left (by omega : t ≤ w_end.length)]
      · right; simp [Nat.min_eq_left (by omega : t ≤ w_end.length)]
    set y' := γ'.getLastD r with hy'def
    have hCD1 : 2 * C_reg * Real.sqrt 2 ≤ C_D := le_max_left _ _
    have hCD2 : C_sp * max (Real.sqrt 2) (rhoC d)⁻¹ ≤ C_D := le_max_right _ _
    have hsq_step : (Real.sqrt (((l_obs - t - 3 : ℕ) : ℝ)))⁻¹ ≤
        Real.sqrt 2 / Real.sqrt (((l_obs - t - 2 : ℕ) : ℝ)) := by
      have h1 : (1 : ℝ) ≤ ((l_obs - t - 3 : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ l_obs - t - 3 by omega)
      have h2 : (((l_obs - t - 2 : ℕ) : ℝ)) / 2 ≤ ((l_obs - t - 3 : ℕ) : ℝ) := by
        have : l_obs - t - 2 ≤ 2 * (l_obs - t - 3) := by omega
        have : ((l_obs - t - 2 : ℕ) : ℝ) ≤ 2 * ((l_obs - t - 3 : ℕ) : ℝ) := by exact_mod_cast this
        linarith
      have hpos2 : (0 : ℝ) < ((l_obs - t - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < l_obs - t - 2 by omega)
      have hpos3 : (0 : ℝ) < ((l_obs - t - 3 : ℕ) : ℝ) := by exact_mod_cast (show 0 < l_obs - t - 3 by omega)
      have hsq : Real.sqrt (((l_obs - t - 2 : ℕ) : ℝ)) / Real.sqrt 2 ≤ Real.sqrt (((l_obs - t - 3 : ℕ) : ℝ)) := by
        rw [← Real.sqrt_div hpos2.le]; exact Real.sqrt_le_sqrt h2
      rw [inv_le_comm₀ (Real.sqrt_pos.2 hpos3) (div_pos (Real.sqrt_pos.2 (by norm_num)) (Real.sqrt_pos.2 hpos2))]
      simpa [one_div, inv_div] using hsq
    by_cases hy'sp : y' ∈ sp
    · -- `y'` lies on the spine `sp`: `γ'` is a prefix of `sp`, so `v_base <+: sp_w` and `u' = sp_rem.take |u'|`.
      obtain ⟨j, hj, hspj⟩ := List.mem_iff_getElem.1 hy'sp
      have hsp_take_ip : sp.take (j + 1) ∈ ipath G I r :=
        prefix_mem_ipath G hspec.sp_path (List.take_prefix _ _)
          (by intro h; have := congrArg List.length h; simp [Nat.min_eq_left (by omega : j + 1 ≤ sp.length)] at this)
      have hsp_take_last : (sp.take (j + 1)).getLastD r = y' := by
        have hl : (sp.take (j + 1)).length = j + 1 := by simp [Nat.min_eq_left (by omega : j + 1 ≤ sp.length)]
        rw [getLastD_eq_getElem_of_len r hl, List.getElem_take]; exact hspj
      have hγ'_eq : γ' = sp.take (j + 1) := hspec.tree.uniq γ' hγ' _ hsp_take_ip hsp_take_last.symm
      have hp'_eq : v_base ++ u' = sp_w.take j := by
        rw [← hp', hγ'_eq, ← pword_take G d sl sp j hj]
      have hj_eq : j = v_base.length + u'.length := by
        have := congrArg List.length hp'_eq
        rw [List.length_append, List.length_take, Nat.min_eq_left (by
          rw [hspwdef, pword_length G d sl (ne_nil_of_mem_ipath G hspec.sp_path)]; omega)] at this
        exact this.symm
      have hvb_pref : v_base <+: sp_w :=
        (List.prefix_append v_base u').trans (hp'_eq ▸ List.take_prefix j sp_w)
      have hu'_sp : u' = (sp_w.drop v_base.length).take u'.length := by
        have h1 := congrArg (List.drop v_base.length) hp'_eq
        rw [List.drop_left, List.drop_take] at h1
        simpa [hj_eq] using h1
      have hspw_len : sp_w.length = sp.length - 1 :=
        pword_length G d sl (ne_nil_of_mem_ipath G hspec.sp_path)
      have hu'_lt_esp : u'.length < e_sp := by rcases hu'_len with h | h <;> omega
      have ht_lt_esp : t < e_sp := by rcases hu'_len with h | h <;> omega
      have hsp_b := hspine V G hR sl hcrit hlo hspec σ v_base hTFT hvb_pref u'.length
        (by rcases hu'_len with h | h <;> omega) hu'_lt_esp (by rcases hu'_len with h | h <;> omega)
      rw [← hu'_sp] at hsp_b
      refine hsp_b.trans ?_
      rw [hRHSdef, if_pos ⟨hvb_pref, ht_lt_esp⟩]
      have hterm1 : 1 / Real.sqrt (((l_obs - 1 - 1 - u'.length : ℕ) : ℝ)) ≤
          Real.sqrt 2 * (1 / Real.sqrt (((l_obs - t - 2 : ℕ) : ℝ))) := by
        rcases hu'_len with h | h
        · rw [h, show l_obs - 1 - 1 - t = l_obs - t - 2 by omega]
          have : (1 : ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
          nlinarith [show (0 : ℝ) ≤ 1 / Real.sqrt (((l_obs - t - 2 : ℕ) : ℝ)) by positivity]
        · rw [h, show l_obs - 1 - 1 - (t + 1) = l_obs - t - 3 by omega, one_div]
          calc (Real.sqrt (((l_obs - t - 3 : ℕ) : ℝ)))⁻¹
              ≤ Real.sqrt 2 / Real.sqrt (((l_obs - t - 2 : ℕ) : ℝ)) := hsq_step
            _ = Real.sqrt 2 * (1 / Real.sqrt (((l_obs - t - 2 : ℕ) : ℝ))) := by ring
      have hterm3 : (rhoC d) ^ (e_sp - u'.length) ≤ (rhoC d)⁻¹ * (rhoC d) ^ (e_sp - t) := by
        rcases hu'_len with h | h
        · rw [h]
          have h1 : (1 : ℝ) ≤ (rhoC d)⁻¹ := one_le_inv₀ hρpos |>.2 hρlt1.le
          nlinarith [pow_nonneg hρpos.le (e_sp - t)]
        · rw [h]
          have hsub : e_sp - t = (e_sp - (t + 1)) + 1 := by omega
          rw [hsub, pow_succ']
          have : (rhoC d)⁻¹ * (rhoC d * (rhoC d) ^ (e_sp - (t + 1))) = (rhoC d) ^ (e_sp - (t + 1)) := by
            rw [← mul_assoc, inv_mul_cancel₀ hρpos.ne', one_mul]
          linarith
      have hm1 : Real.sqrt 2 ≤ max (Real.sqrt 2) (rhoC d)⁻¹ := le_max_left _ _
      have h1sq2 : (1 : ℝ) ≤ Real.sqrt 2 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      have hm2 : (1 : ℝ) ≤ max (Real.sqrt 2) (rhoC d)⁻¹ := h1sq2.trans hm1
      have hm3 : (rhoC d)⁻¹ ≤ max (Real.sqrt 2) (rhoC d)⁻¹ := le_max_right _ _
      have hsum : C_sp * (1 / Real.sqrt (((l_obs - 1 - 1 - u'.length : ℕ) : ℝ)) + 1 / Real.sqrt (R : ℝ) +
          (rhoC d) ^ (e_sp - u'.length)) ≤
          C_sp * max (Real.sqrt 2) (rhoC d)⁻¹ * (1 / Real.sqrt (((l_obs - t - 2 : ℕ) : ℝ)) +
            1 / Real.sqrt (R : ℝ) + (rhoC d) ^ (e_sp - t)) := by
        have hpos1 : (0 : ℝ) ≤ 1 / Real.sqrt (((l_obs - t - 2 : ℕ) : ℝ)) := by positivity
        have hpos2 : (0 : ℝ) ≤ 1 / Real.sqrt (R : ℝ) := by positivity
        have hpos3 : (0 : ℝ) ≤ (rhoC d) ^ (e_sp - t) := pow_nonneg hρpos.le _
        have hinner : 1 / Real.sqrt (((l_obs - 1 - 1 - u'.length : ℕ) : ℝ)) + 1 / Real.sqrt (R : ℝ) +
            (rhoC d) ^ (e_sp - u'.length) ≤
            max (Real.sqrt 2) (rhoC d)⁻¹ * (1 / Real.sqrt (((l_obs - t - 2 : ℕ) : ℝ)) +
              1 / Real.sqrt (R : ℝ) + (rhoC d) ^ (e_sp - t)) := by nlinarith
        calc C_sp * _ ≤ C_sp * (max (Real.sqrt 2) (rhoC d)⁻¹ * _) := mul_le_mul_of_nonneg_left hinner hCsp0
          _ = _ := by ring
      exact hsum.trans (mul_le_mul_of_nonneg_right hCD2 (by positivity))
    · -- `y' ∉ sp`: `y'` has a `RegAnchor` of depth `D_{y'}`! Show `min (l_obs - 1 - |u'| - 1) (D_{y'} - 2) ≥ min (l_obs - t - 3) (R - 2)`.
      obtain ⟨p_y', D_y', ha', hsp_out'⟩ := hspec.reg_of_not_sp y' (getLastD_mem_I G hγ') hy'sp
      have hr_out' : r ∉ fwdSet G p_y' y' D_y' :=
        hsp_out' r (List.mem_of_head? ((mem_ipath G).1 hspec.sp_path).1.1)
      have hfc := occMsg_regAnchor_fullCrit G hd sl hcrit hspec σ v_base u' hTFT hγ' hp' ha' hr_out'
      have hclose := (hfull T lam_base hlamT u' _ hfc).2
      -- Lower-bound `D_y'` by `min (l_obs - t) R` (either `l_obs - t ≤ D_y'` or `R ≤ D_y'`).
      have hDy'_lb : min (l_obs - t) R ≤ D_y' := by
        -- Consider `y_t = γ_end[v_base.length + t]`.
        set y_t := γ_end[v_base.length + t]'(by omega) with hytdef
        have hγt_ip : γ_end.take (v_base.length + t + 1) ∈ ipath G I r :=
          prefix_mem_ipath G hγ_end (List.take_prefix _ _)
            (by intro h; have := congrArg List.length h; simp [Nat.min_eq_left (by omega : v_base.length + t + 1 ≤ γ_end.length)] at this)
        have hγt_pw : pword G d sl (γ_end.take (v_base.length + t + 1)) = v_base ++ w_end.take t := by
          rw [← pword_take G d sl γ_end (v_base.length + t) (by omega), hp_end, List.take_append]; simp
        have hγt_last : (γ_end.take (v_base.length + t + 1)).getLastD r = y_t := by
          have hl : (γ_end.take (v_base.length + t + 1)).length = v_base.length + t + 1 := by
            simp [Nat.min_eq_left (by omega : v_base.length + t + 1 ≤ γ_end.length)]
          rw [getLastD_eq_getElem_of_len r hl, List.getElem_take]
        rcases hu'_form with rfl | ⟨c, rfl⟩
        · -- `u' = w_end.take t`, so `γ' = γ_end.take (v_base.length + t + 1)` and `y' = y_t`.
          have hγ'_eq : γ' = γ_end.take (v_base.length + t + 1) :=
            pword_inj G d sl ((mem_ipath G).1 hγ').1.1 ((mem_ipath G).1 hγt_ip).1.1
              ((mem_ipath G).1 hγ').1.2.2 ((mem_ipath G).1 hγt_ip).1.2.2 (hp'.trans hγt_pw.symm)
          obtain ⟨h2', hprev'⟩ := regAnchor_parent_on_path G hspec ha' hr_out' hγ' rfl
          have hprev_el : γ_end[v_base.length + t - 1]'(by omega) = p_y' := by
            have hγ'len : γ'.length = v_base.length + t + 1 := by
              rw [hγ'_eq, List.length_take, Nat.min_eq_left (by omega)]
            have hdl : γ'.dropLast.length = v_base.length + t := by
              rw [List.length_dropLast, hγ'len]; simp
            have h1 : γ'[v_base.length + t - 1]'(by omega) = p_y' := by
              rw [← hprev', getLastD_eq_getElem_of_len (q := γ'.dropLast) (n := v_base.length + t - 1) r (by omega),
                List.getElem_dropLast (by omega)]
            have h2 : γ_end[v_base.length + t - 1]'(by omega) =
                (γ_end.take (v_base.length + t + 1))[v_base.length + t - 1]'(by
                  rw [List.length_take, Nat.min_eq_left (by omega)]; omega) :=
              (List.getElem_take).symm
            simp only [← hγ'_eq] at h2
            rw [h2, h1]
          have hyt_eq : γ_end[v_base.length + t]'(by omega) = y' := by rw [← hytdef, ← hγt_last, ← hγ'_eq]
          have ha_end : RegAnchor G d O R I (γ_end[v_base.length + t]'(by omega))
              (γ_end[v_base.length + t - 1]'(by omega)) D_y' := by rw [hyt_eq, hprev_el]; exact ha'
          have hdesc := regAnchor_desc_step G hspec hγ_end (by omega) (by omega) ha_end
            (γ_end.length - 1 - (v_base.length + t)) (by omega)
          exact le_trans (min_le_left _ _) (by omega)
        · -- `u' = w_end.take t ++ [c]`: `γ' = γ_end.take (v_base.length + t + 1) ++ [y']` so `p_y' = y_t`.
          have h2' : 2 ≤ γ'.length := by
            have h1 := pword_length G d sl (ne_nil_of_mem_ipath G hγ')
            rw [hp'] at h1; simp [Nat.min_eq_left (by omega : t ≤ w_end.length)] at h1; omega
          have hdl_ne : γ'.dropLast ≠ [] := by intro h; have := congrArg List.length h; simp at this; omega
          have hdl_ip : γ'.dropLast ∈ ipath G I r := prefix_mem_ipath G hγ' (List.dropLast_prefix γ') hdl_ne
          have hdl_eq : γ'.dropLast = γ_end.take (v_base.length + t + 1) :=
            pword_inj G d sl ((mem_ipath G).1 hdl_ip).1.1 ((mem_ipath G).1 hγt_ip).1.1
              ((mem_ipath G).1 hdl_ip).1.2.2 ((mem_ipath G).1 hγt_ip).1.2.2
              (by rw [pword_dropLast G d sl h2', hp', ← List.append_assoc, List.dropLast_concat, hγt_pw])
          have hpy'_eq : p_y' = y_t := by
            have hprev' := (regAnchor_parent_on_path G hspec ha' hr_out' hγ' rfl).2
            rw [← hprev', hdl_eq, hγt_last]
          by_cases hyt_sp : y_t ∈ sp
          · -- `y_t ∈ sp`: `y'` is a side child of `sp[v_base.length + t]`, so `R ≤ D_y'`!
            obtain ⟨j, hj, hspj⟩ := List.mem_iff_getElem.1 hyt_sp
            have hsp_tk : sp.take (j + 1) ∈ ipath G I r :=
              prefix_mem_ipath G hspec.sp_path (List.take_prefix _ _)
                (by intro h; have := congrArg List.length h; simp [Nat.min_eq_left (by omega : j + 1 ≤ sp.length)] at this)
            have hsp_tk_last : (sp.take (j + 1)).getLastD r = y_t := by
              have hl : (sp.take (j + 1)).length = j + 1 := by simp [Nat.min_eq_left (by omega : j + 1 ≤ sp.length)]
              rw [getLastD_eq_getElem_of_len r hl, List.getElem_take]; exact hspj
            have htk_eq : γ_end.take (v_base.length + t + 1) = sp.take (j + 1) :=
              hspec.tree.uniq _ hγt_ip _ hsp_tk (hγt_last.trans hsp_tk_last.symm)
            have hj_eq : j = v_base.length + t := by
              have := congrArg List.length htk_eq
              simp [Nat.min_eq_left (by omega : v_base.length + t + 1 ≤ γ_end.length),
                Nat.min_eq_left (by omega : j + 1 ≤ sp.length)] at this; omega
            have hspw_len : sp_w.length = sp.length - 1 :=
              pword_length G d sl (ne_nil_of_mem_ipath G hspec.sp_path)
            have hj_lt : j + 1 < sp.length := by
              by_contra hge
              have hj_last : j = sp.length - 1 := by omega
              exact hne1 (by omega)
            obtain ⟨_, _, hsp_s⟩ := hspec.sp_props j hj_lt
            have hadj_ty : G.Adj (sp[j]'hj) y' := by rw [hspj, ← hpy'_eq]; exact ha'.2.2.2.1
            have hy'_ne1 : y' ≠ sp[j + 1]'hj_lt := fun h => hy'sp (h ▸ List.getElem_mem hj_lt)
            have hy'_ne2 : j = 0 ∨ y' ≠ sp[j - 1]'(by omega) :=
              Or.inr (fun h => hy'sp (h ▸ List.getElem_mem (by omega)))
            obtain ⟨_, _, D_z, hDzR, ha_z, _⟩ := hsp_s y' hadj_ty hy'_ne1 hy'_ne2
            rw [hspj, ← hpy'_eq] at ha_z
            have hDeq := regAnchor_D_unique G hd ha' ha_z
            exact le_trans (min_le_right _ _) (hDeq.symm ▸ hDzR)
          · -- `y_t ∉ sp`: `y_t` has `RegAnchor` of depth `D_t ≥ l_obs - t + 1`, and `y'` is a forward child!
            obtain ⟨p_t, D_t, ha_t, hsp_t⟩ := hspec.reg_of_not_sp y_t (hγt_last ▸ getLastD_mem_I G hγt_ip) hyt_sp
            have hr_t : r ∉ fwdSet G p_t y_t D_t := hsp_t r (List.mem_of_head? ((mem_ipath G).1 hspec.sp_path).1.1)
            obtain ⟨_, hprev_t⟩ := regAnchor_parent_on_path G hspec ha_t hr_t hγt_ip hγt_last
            have hpt_el : γ_end[v_base.length + t - 1]'(by omega) = p_t := by
              have hdl : (γ_end.take (v_base.length + t + 1)).dropLast.length = v_base.length + t := by
                rw [List.length_dropLast, List.length_take, Nat.min_eq_left (by omega)]; simp
              rw [← hprev_t, getLastD_eq_getElem_of_len (n := v_base.length + t - 1) r (by omega),
                List.getElem_dropLast (by omega), List.getElem_take]
            have ha_end_t : RegAnchor G d O R I (γ_end[v_base.length + t]'(by omega))
                (γ_end[v_base.length + t - 1]'(by omega)) D_t := by rw [hpt_el]; exact ha_t
            have hdesc := regAnchor_desc_step G hspec hγ_end (by omega) (by omega) ha_end_t
              (γ_end.length - 1 - (v_base.length + t)) (by omega)
            have hDt_ge : l_obs - t + 1 ≤ D_t := by omega
            have hy'_ne_pt : y' ≠ p_t := by
              have hnd' := ((mem_ipath G).1 hγ').1.2.1
              have hne' := ne_nil_of_mem_ipath G hγ'
              have hsp' : γ'.dropLast ++ [y'] = γ' := by
                have : y' = γ'.getLast hne' := by
                  rw [hy'def, List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hne']; rfl
                rw [this, List.dropLast_append_getLast hne']
              rw [← hsp', List.nodup_append] at hnd'
              have hpt_in : p_t ∈ γ'.dropLast := by
                rw [hdl_eq, ← hpt_el]
                have : (γ_end.take (v_base.length + t + 1))[v_base.length + t - 1]'(by
                    rw [List.length_take, Nat.min_eq_left (by omega : v_base.length + t + 1 ≤ γ_end.length)]; omega) =
                    γ_end[v_base.length + t - 1]'(by omega) := List.getElem_take
                rw [← this]; exact List.getElem_mem _
              intro h; exact hnd'.2.2 p_t hpt_in y' (List.mem_singleton_self y') h.symm
            have hy'_kids : y' ∈ kidsF G p_t y_t :=
              mem_erase.2 ⟨hy'_ne_pt, (SimpleGraph.mem_neighborFinset G y_t y').2 (hpy'_eq ▸ ha'.2.2.2.1)⟩
            have ha_step := regAnchor_step G ha_t (by omega) hy'_kids
            have hDeq := regAnchor_D_unique G hd (hpy'_eq ▸ ha') ha_step
            exact le_trans (min_le_left _ _) (by omega)
      -- Now plug `min (l_obs - t - 3) (R - 2) ≤ min (l_obs - 1 - u'.length - 1) (D_y' - 2)` into `hclose`!
      have hmin_le : min (l_obs - t - 3) (R - 2) ≤ min (l_obs - 1 - u'.length - 1) (D_y' - 2) := by
        rcases hu'_len with h | h <;> omega
      have hsq_R : (R : ℝ) / 2 ≤ ((R - 2 : ℕ) : ℝ) + 1 := by
        have : (4 : ℝ) ≤ R := by exact_mod_cast hR
        have hsub : ((R - 2 : ℕ) : ℝ) = (R : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
        linarith
      have hinv_R : (Real.sqrt (((R - 2 : ℕ) : ℝ) + 1))⁻¹ ≤ Real.sqrt 2 / Real.sqrt (R : ℝ) := by
        have hRpos : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
        have hsq : Real.sqrt (R : ℝ) / Real.sqrt 2 ≤ Real.sqrt (((R - 2 : ℕ) : ℝ) + 1) := by
          rw [← Real.sqrt_div hRpos.le]; exact Real.sqrt_le_sqrt hsq_R
        rw [inv_le_comm₀ (Real.sqrt_pos.2 (by positivity)) (by positivity)]
        simpa [one_div, inv_div] using hsq
      have hH_eq : ((l_obs - t - 3 : ℕ) : ℝ) + 1 = ((l_obs - t - 2 : ℕ) : ℝ) := by
        have : l_obs - t - 3 + 1 = l_obs - t - 2 := by omega
        exact_mod_cast this
      have hnonneg_if : (0 : ℝ) ≤ if v_base <+: sp_w ∧ t < e_sp then (rhoC d) ^ (e_sp - t) else 0 := by
        split_ifs
        · exact pow_nonneg hρpos.le _
        · exact le_rfl
      have h1_le_sq2 : (1 : ℝ) ≤ Real.sqrt 2 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by norm_num)
      have hstep1 : (Real.sqrt (((l_obs - t - 2 : ℕ) : ℝ)))⁻¹ + Real.sqrt 2 / Real.sqrt (R : ℝ) ≤
          Real.sqrt 2 * (1 / Real.sqrt (((l_obs - t - 2 : ℕ) : ℝ)) + 1 / Real.sqrt (R : ℝ)) := by
        have hinv_nn : (0 : ℝ) ≤ (Real.sqrt (((l_obs - t - 2 : ℕ) : ℝ)))⁻¹ := by positivity
        have hdiv : Real.sqrt 2 / Real.sqrt (R : ℝ) = Real.sqrt 2 * (1 / Real.sqrt (R : ℝ)) := by ring
        have hinv1 : (Real.sqrt (((l_obs - t - 2 : ℕ) : ℝ)))⁻¹ = 1 / Real.sqrt (((l_obs - t - 2 : ℕ) : ℝ)) :=
          (one_div _).symm
        nlinarith [h1_le_sq2, hinv_nn, hdiv, hinv1]
      calc |occMsg T lam_base u' - (d : ℝ)⁻¹|
          ≤ 2 * C_reg / Real.sqrt (((min (l_obs - 1 - u'.length - 1) (D_y' - 2) : ℕ) : ℝ) + 1) := hclose
        _ ≤ 2 * C_reg / Real.sqrt (((min (l_obs - t - 3) (R - 2) : ℕ) : ℝ) + 1) := by gcongr
        _ = 2 * C_reg * (Real.sqrt (((min (l_obs - t - 3) (R - 2) : ℕ) : ℝ) + 1))⁻¹ := div_eq_mul_inv _ _
        _ ≤ 2 * C_reg * ((Real.sqrt (((l_obs - t - 3 : ℕ) : ℝ) + 1))⁻¹ +
              (Real.sqrt (((R - 2 : ℕ) : ℝ) + 1))⁻¹) :=
            mul_le_mul_of_nonneg_left (inv_sqrt_min_add_one _ _) (by positivity)
        _ ≤ 2 * C_reg * ((Real.sqrt (((l_obs - t - 2 : ℕ) : ℝ)))⁻¹ + Real.sqrt 2 / Real.sqrt (R : ℝ)) := by
            rw [hH_eq]; gcongr
        _ ≤ 2 * C_reg * (Real.sqrt 2 * (1 / Real.sqrt (((l_obs - t - 2 : ℕ) : ℝ)) + 1 / Real.sqrt (R : ℝ))) :=
            mul_le_mul_of_nonneg_left hstep1 (by positivity)
        _ = 2 * C_reg * Real.sqrt 2 * (1 / Real.sqrt (((l_obs - t - 2 : ℕ) : ℝ)) + 1 / Real.sqrt (R : ℝ)) := by ring
        _ ≤ C_D * (1 / Real.sqrt (((l_obs - t - 2 : ℕ) : ℝ)) + 1 / Real.sqrt (R : ℝ)) :=
            mul_le_mul_of_nonneg_right hCD1 (by positivity)
        _ ≤ RHS := by
            rw [hRHSdef]
            exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hnonneg_if) (by positivity)
  -- Apply `hbound_T` to `T_outer` (baseline) and `truncPin T_outer l_obs β'` (all posteriors `β'`).
  unfold SCHeat.thetaInf
  refine Finset.sup'_le _ _ fun u' hu' => max_le (hbound_T T_outer hTF u' hu') ?_
  refine Finset.sup'_le _ _ fun β' hβ' => ?_
  have hu'_lt : u'.length < l_obs := by
    rcases mem_insert.1 hu' with rfl | hkid
    · simp [Nat.min_eq_left (by omega : t ≤ w_end.length)]; omega
    · obtain ⟨c, _, rfl⟩ := mem_image.1 hkid
      simp [Nat.min_eq_left (by omega : t ≤ w_end.length)]; omega
  unfold SCHeat.postMsg
  rw [if_neg (ne_of_lt hu'_lt)]
  exact hbound_T _ (truncFull_truncPin hTF (mem_powerset.1 hβ')) u' hu'

/-- Sum of `1 / √(m)` over `N` consecutive positive integers is at most `2 * √N`. -/
lemma sum_inv_sqrt_shift_le (a N : ℕ) :
    ∑ k ∈ range N, (Real.sqrt (((a + k + 1 : ℕ) : ℝ)))⁻¹ ≤ 2 * Real.sqrt (N : ℝ) := by
  have hterm : ∀ k ∈ range N, (Real.sqrt (((a + k + 1 : ℕ) : ℝ)))⁻¹ ≤
      (Real.sqrt (((k + 1 : ℕ) : ℝ)))⁻¹ := fun k _ => by
    gcongr; exact_mod_cast (show k ≤ a + k by omega)
  have hbij : ∑ k ∈ range N, (Real.sqrt (((k + 1 : ℕ) : ℝ)))⁻¹ =
      ∑ m ∈ Icc 1 N, (Real.sqrt (m : ℝ))⁻¹ := by
    refine Finset.sum_nbij (fun k => k + 1) (fun k hk => mem_Icc.2 ⟨by omega, by simp at hk; omega⟩)
      (fun _ _ _ _ h => by dsimp only at h; omega)
      (fun m hm => ⟨m - 1, mem_range.2 (by simp at hm; omega), by dsimp only; simp at hm; omega⟩)
      (fun _ _ => rfl)
  exact (sum_le_sum hterm).trans (hbij ▸ sum_inv_sqrt_le N)

/-- **Block defect-sum bound (`C_θ` in `CoefD5Stmt`, independent of `L, R, c0, K`)**
(`C3-overlap.md` Lemma E / `overlap.md:88–95`). -/
lemma sum_thetaInf_block {d : ℕ} (hd : 2 ≤ d) :
    ∃ C_θ : ℝ, 0 ≤ C_θ ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ∀ {R : ℕ}, 4 ≤ R →
      ∀ (sl : Walks.SlotLabel G d) {lamLo M : ℝ} {lam : V → ℝ} {O I : Finset V} {r : V}
        {sp : List V}, (∀ v, v ∉ O → lam v = lamc d) → 0 < lamLo →
        BatchTreeSpec G d lamLo lam O R M I r sp →
        ∀ (σ : V → Bool) (v0 : Wd d) {l a L : ℕ}, 1 ≤ L →
          let S := SCHeat.shiftS (freeS G d sl lam I r σ) v0
          let lamT := SCHeat.shiftL (fun w => lam (wlab G d sl r w)) v0
          let Iocc := ((occW G d sl lam I r σ).filter (fun γ => v0 <+: γ)).image (fun γ => γ.drop v0.length)
          ∀ z ∈ S, z.length < l → a ≤ z.length → z ∈ SCHeat.truncPin S l (SCHeat.lev l Iocc) →
            ∑ t ∈ range (L * ((z.drop a).length / L)),
              SCHeat.thetaInf d (SCHeat.shiftS (SCHeat.truncPin S l (SCHeat.lev l Iocc)) (z.take a))
                (SCHeat.shiftL lamT (z.take a)) (L * (t / L + 1)) ((z.drop a).take t) ≤
              C_θ * (((z.drop a).length : ℝ) / Real.sqrt (L : ℝ) +
                ((z.drop a).length : ℝ) / Real.sqrt (R : ℝ) + 1) := by
  obtain ⟨C_D, hCD0, hmaster⟩ := thetaInf_batch_bound hd
  have hρpos := rhoC_pos hd
  have hρlt1 := rhoC_lt_one hd
  set C_θ : ℝ := max (3 + 2 * C_D) (3 + C_D / (1 - rhoC d)) with hCθdef
  refine ⟨C_θ, by positivity, fun V _ _ G _ {R} hR sl {lamLo M lam O I r sp} hcrit hlo hspec σ v0 {l a L} hL => ?_⟩
  dsimp only
  intro z hzS hzl ha hzTp
  set S0 := freeS G d sl lam I r σ with hS0def
  set S := SCHeat.shiftS S0 v0 with hSdef
  set Iocc := ((occW G d sl lam I r σ).filter (fun γ => v0 <+: γ)).image (fun γ => γ.drop v0.length) with hIoccdef
  set Tp := SCHeat.truncPin S l (SCHeat.lev l Iocc) with hTpdef
  set S_sh := SCHeat.shiftS Tp (z.take a) with hSshdef
  set v_base := v0 ++ z.take a with hvbdef
  set lam_base := SCHeat.shiftL (fun w => lam (wlab G d sl r w)) v_base with hlbdef
  have hlam_eq : SCHeat.shiftL (SCHeat.shiftL (fun w => lam (wlab G d sl r w)) v0) (z.take a) = lam_base := by
    funext w; simp [SCHeat.shiftL, hlbdef, hvbdef, List.append_assoc]
  rw [hlam_eq]
  set z' := z.drop a with hz'def
  set q := z'.length / L with hqdef
  set N := L * q with hNdef
  have hN_le : N ≤ z'.length := Nat.mul_div_le z'.length L
  have hz'_mem : z' ∈ SCHeat.shiftS S0 v_base := by
    rw [mem_shiftS_iff, hvbdef, List.append_assoc, List.take_append_drop]
    exact (mem_shiftS_iff S0 v0 z).1 hzS
  have hlam_sh : ∀ w ∈ S_sh, 0 ≤ lam_base w ∧ lam_base w ≤ lamc d := fun w hw => by
    have h1 : z.take a ++ w ∈ Tp := (mem_shiftS_iff Tp (z.take a) w).1 hw
    have h2 : z.take a ++ w ∈ S := (mem_filter.1 (mem_filter.1 h1).1).1
    have h3 : v_base ++ w ∈ S0 := by
      rw [hvbdef, List.append_assoc]; exact (mem_shiftS_iff S0 v0 _).1 h2
    exact freeS_lam_bounds G hd sl hlo hspec.tree σ _ h3
  set sp_w := pword G d sl sp with hspwdef
  set e_sp := sp_w.length - v_base.length with hespdef
  -- For each `t ∈ range N`, `l_t := L * (t / L + 1) ≤ N ≤ z'.length < l - a`, so `TruncFull S_base S_sh (l_t - 1)` holds!
  have hTF_t : ∀ t ∈ range N,
      TruncFull (SCHeat.shiftS S0 v_base) S_sh (L * (t / L + 1) - 1) := by
    intro t ht
    have htlt : t < L * q := mem_range.1 ht
    have hlt_le : L * (t / L + 1) ≤ N := by
      have : t / L < q := (Nat.div_lt_iff_lt_mul (by omega)).2 (by rwa [mul_comm])
      exact Nat.mul_le_mul_left L (Nat.succ_le_of_lt this)
    refine ⟨fun w hw => ?_, fun w hw hlen => ?_⟩
    · rw [mem_shiftS_iff] at hw ⊢
      have h1 : z.take a ++ w ∈ S := (mem_filter.1 (mem_filter.1 hw).1).1
      rw [hvbdef, List.append_assoc]; exact (mem_shiftS_iff S0 v0 _).1 h1
    · rw [mem_shiftS_iff] at hw ⊢
      have h1 : z.take a ++ w ∈ S := by
        rw [mem_shiftS_iff, ← List.append_assoc]; exact hw
      have hza_len : (z.take a).length = a := by simp [Nat.min_eq_left ha]
      have hz'_len : z'.length = z.length - a := List.length_drop
      simp only [hTpdef, SCHeat.truncPin, mem_filter]
      refine ⟨⟨h1, by simp [hza_len]; omega⟩, fun s hs hdl => ?_⟩
      simp only [SCHeat.lev, mem_filter] at hs
      have := congrArg List.length hdl
      simp [hs.2, hza_len] at this; omega
  -- Pointwise bound on each `t ∈ range N`: split into global bad (`≤ 3`), per-block bad (`L - t%L < 4`), and good.
  set f_glob : ℕ → ℝ := fun t =>
    (if v_base.length + t = 0 ∨ t = e_sp ∨ t + 1 = e_sp then 1 else 0) +
    (if t < e_sp then C_D * (rhoC d) ^ (e_sp - t) else 0)
  set f_blk : ℕ → ℝ := fun t =>
    (if L - t % L < 4 then 1 else C_D / Real.sqrt (((L - t % L - 2 : ℕ) : ℝ))) +
    C_D / Real.sqrt (R : ℝ)
  have hpt : ∀ t ∈ range N, SCHeat.thetaInf d S_sh lam_base (L * (t / L + 1)) (z'.take t) ≤
      f_glob t + f_blk t := by
    intro t ht
    have htlt : t < L * q := mem_range.1 ht
    have hlt_le : L * (t / L + 1) ≤ N := by
      have : t / L < q := (Nat.div_lt_iff_lt_mul (by omega)).2 (by rwa [mul_comm])
      exact Nat.mul_le_mul_left L (Nat.succ_le_of_lt this)
    have hlt_sub : L * (t / L + 1) - t = L - t % L := by
      have hdm := Nat.div_add_mod t L
      have hmod := Nat.mod_lt t (by omega : 0 < L)
      have : L * (t / L + 1) = L * (t / L) + L := by ring
      omega
    have hle1 : SCHeat.thetaInf d S_sh lam_base (L * (t / L + 1)) (z'.take t) ≤ 1 :=
      thetaInf_le_one hd S_sh lam_base hlam_sh _ _
    have hfg0 : 0 ≤ f_glob t := by unfold f_glob; split_ifs <;> positivity
    have hfb0 : 0 ≤ f_blk t := by unfold f_blk; split_ifs <;> positivity
    by_cases hbad1 : v_base.length + t = 0 ∨ t = e_sp ∨ t + 1 = e_sp
    · have : 1 ≤ f_glob t := by unfold f_glob; rw [if_pos hbad1]; split_ifs <;> linarith [pow_nonneg hρpos.le (e_sp - t), mul_nonneg hCD0 (pow_nonneg hρpos.le (e_sp - t))]
      linarith
    · by_cases hbad2 : L - t % L < 4
      · have : 1 ≤ f_blk t := by
          unfold f_blk; rw [if_pos hbad2]
          have : 0 ≤ C_D / Real.sqrt (R : ℝ) := by positivity
          linarith
        linarith
      · push Not at hbad1 hbad2
        have hm := hmaster V G hR sl hcrit hlo hspec σ v_base (hTF_t t ht) z' hz'_mem
          (hlt_le.trans hN_le) t (by omega) (by omega) hbad1.2.1 hbad1.2.2
        have hlt_sub2 : L * (t / L + 1) - t - 2 = L - t % L - 2 := by omega
        rw [hlt_sub2, ← hspwdef, ← hespdef] at hm
        refine hm.trans ?_
        unfold f_glob f_blk
        rw [if_neg (show ¬ (v_base.length + t = 0 ∨ t = e_sp ∨ t + 1 = e_sp) by omega),
          if_neg (show ¬ (L - t % L < 4) by omega)]
        by_cases hte : t < e_sp
        · rw [if_pos hte]
          by_cases hvp : v_base <+: sp_w
          · rw [if_pos ⟨hvp, hte⟩]; ring_nf; linarith
          · rw [if_neg (fun h => hvp h.1)]; ring_nf
            linarith [mul_nonneg hCD0 (pow_nonneg hρpos.le (e_sp - t))]
        · rw [if_neg hte, if_neg (fun h => hte h.2)]; ring_nf; linarith
  -- Sum `f_glob` over `range N`: ≤ 3 + C_D / (1 - rhoC d).
  have hsum_glob : ∑ t ∈ range N, f_glob t ≤ 3 + C_D / (1 - rhoC d) := by
    unfold f_glob
    rw [sum_add_distrib]
    have h1 : ∑ t ∈ range N, (if v_base.length + t = 0 ∨ t = e_sp ∨ t + 1 = e_sp then (1 : ℝ) else 0) ≤ 3 := by
      have hle : ∀ t ∈ range N,
          (if v_base.length + t = 0 ∨ t = e_sp ∨ t + 1 = e_sp then (1 : ℝ) else 0) ≤
          (if t = 0 then (1 : ℝ) else 0) + (if t = e_sp then (1 : ℝ) else 0) +
            (if t = e_sp - 1 then (1 : ℝ) else 0) := fun t _ => by
        split_ifs <;> first | (exfalso; omega) | norm_num
      refine (sum_le_sum hle).trans ?_
      rw [sum_add_distrib, sum_add_distrib]
      have hs : ∀ a : ℕ, ∑ t ∈ range N, (if t = a then (1 : ℝ) else 0) ≤ 1 := fun a => by
        rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
      linarith [hs 0, hs e_sp, hs (e_sp - 1)]
    have h2 : ∑ t ∈ range N, (if t < e_sp then C_D * (rhoC d) ^ (e_sp - t) else 0) ≤
        C_D / (1 - rhoC d) := by
      have hsub : (range N).filter (fun t => t < e_sp) ⊆ range e_sp := fun t ht =>
        mem_range.2 (mem_filter.1 ht).2
      rw [← Finset.sum_filter]
      calc ∑ t ∈ (range N).filter (fun t => t < e_sp), C_D * (rhoC d) ^ (e_sp - t)
          ≤ ∑ t ∈ range e_sp, C_D * (rhoC d) ^ (e_sp - t) :=
            sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = C_D * ∑ t ∈ range e_sp, (rhoC d) ^ (e_sp - t) := (mul_sum _ _ _).symm
        _ ≤ C_D * ∑ k ∈ range (e_sp + 1), (rhoC d) ^ k := by
            refine mul_le_mul_of_nonneg_left ?_ hCD0
            have hinj : Set.InjOn (fun t => e_sp - t) (range e_sp : Set ℕ) := fun t₁ h1 t₂ h2 heq => by
              dsimp only at heq; simp at h1 h2; omega
            rw [← Finset.sum_image (f := fun k => (rhoC d) ^ k) hinj]
            refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun _ _ _ => pow_nonneg hρpos.le _)
            obtain ⟨t, ht, rfl⟩ := mem_image.1 hk; exact mem_range.2 (by simp at ht; omega)
        _ ≤ C_D * (1 - rhoC d)⁻¹ := mul_le_mul_of_nonneg_left (geom_sum_le_inv hρpos.le hρlt1 _) hCD0
        _ = C_D / (1 - rhoC d) := (div_eq_mul_inv _ _).symm
    linarith
  -- Sum `f_blk` over `range (L * q)` block by block:
  have hsum_blk : ∑ t ∈ range N, f_blk t ≤
      (3 + 2 * C_D) * ((z'.length : ℝ) / Real.sqrt (L : ℝ)) +
      C_D * ((z'.length : ℝ) / Real.sqrt (R : ℝ)) := by
    unfold f_blk
    rw [sum_add_distrib]
    have hR_part : ∑ _t ∈ range N, C_D / Real.sqrt (R : ℝ) ≤ C_D * ((z'.length : ℝ) / Real.sqrt (R : ℝ)) := by
      simp only [sum_const, card_range, nsmul_eq_mul]
      have hN' : (N : ℝ) ≤ (z'.length : ℝ) := by exact_mod_cast hN_le
      calc (N : ℝ) * (C_D / Real.sqrt (R : ℝ)) = C_D * ((N : ℝ) / Real.sqrt (R : ℝ)) := by ring
        _ ≤ C_D * ((z'.length : ℝ) / Real.sqrt (R : ℝ)) := by gcongr
    -- Rewrite the first sum over `range (L * q)` as `∑ b ∈ range q, ∑ r ∈ range L, g (L - r)`.
    let g : ℕ → ℝ := fun s => if s < 4 then 1 else C_D / Real.sqrt (((s - 2 : ℕ) : ℝ))
    have hblk_eq : ∑ t ∈ range (L * q), g (L - t % L) = q * ∑ r ∈ range L, g (L - r) := by
      have hbi : ∑ t ∈ range (L * q), g (L - t % L) =
          ∑ p ∈ range q ×ˢ range L, g (L - p.2) := by
        refine Finset.sum_nbij (fun t => (t / L, t % L))
          (fun t ht => mem_product.2 ⟨mem_range.2 ((Nat.div_lt_iff_lt_mul (by omega)).2
            (by rw [mul_comm]; exact mem_range.1 ht)), mem_range.2 (Nat.mod_lt t (by omega))⟩)
          (fun t₁ _ t₂ _ heq => by
            have h1 : t₁ / L = t₂ / L := congrArg Prod.fst heq
            have h2 : t₁ % L = t₂ % L := congrArg Prod.snd heq
            rw [← Nat.div_add_mod t₁ L, ← Nat.div_add_mod t₂ L, h1, h2])
          (fun p hp => ⟨L * p.1 + p.2, mem_range.2 (by
              have h1 := mem_range.1 (mem_product.1 hp).1
              have h2 := mem_range.1 (mem_product.1 hp).2
              have : L * p.1 + p.2 < L * (p.1 + 1) := by nlinarith
              exact lt_of_lt_of_le this (Nat.mul_le_mul_left L (Nat.succ_le_of_lt h1))),
            by
              have h2 := mem_range.1 (mem_product.1 hp).2
              ext
              · dsimp only
                rw [Nat.mul_add_div (show 0 < L by omega), Nat.div_eq_of_lt h2, add_zero]
              · simp [Nat.add_mod, Nat.mod_eq_of_lt h2]⟩)
          (fun _ _ => rfl)
      rw [hbi, Finset.sum_product]
      simp only [sum_const, card_range, nsmul_eq_mul]
    have hone_blk : ∑ r ∈ range L, g (L - r) ≤ (3 + 2 * C_D) * Real.sqrt (L : ℝ) := by
      have h1 : ∀ r ∈ range L, g (L - r) ≤
          (if L - r < 4 then (1 : ℝ) else 0) +
          (if 4 ≤ L - r then C_D / Real.sqrt (((L - r - 2 : ℕ) : ℝ)) else 0) := fun r _ => by
        unfold g; split_ifs <;> linarith
      refine (sum_le_sum h1).trans ?_
      rw [sum_add_distrib]
      have hbad3 : ∑ r ∈ range L, (if L - r < 4 then (1 : ℝ) else 0) ≤ 3 := by
        have hle : ∀ r ∈ range L, (if L - r < 4 then (1 : ℝ) else 0) ≤
            (if r = L - 1 then (1 : ℝ) else 0) + (if r = L - 2 then (1 : ℝ) else 0) +
            (if r = L - 3 then (1 : ℝ) else 0) := fun r hr => by
          have := mem_range.1 hr; split_ifs <;> first | (exfalso; omega) | norm_num
        refine (sum_le_sum hle).trans ?_
        rw [sum_add_distrib, sum_add_distrib]
        have hs : ∀ a : ℕ, ∑ r ∈ range L, (if r = a then (1 : ℝ) else 0) ≤ 1 := fun a => by
          rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
        linarith [hs (L - 1), hs (L - 2), hs (L - 3)]
      have hgood : ∑ r ∈ range L, (if 4 ≤ L - r then C_D / Real.sqrt (((L - r - 2 : ℕ) : ℝ)) else 0) ≤
          2 * C_D * Real.sqrt (L : ℝ) := by
        rw [← Finset.sum_filter]
        have hinj : Set.InjOn (fun r => L - r - 2) (((range L).filter (fun r => 4 ≤ L - r)) : Set ℕ) := by
          intro r₁ h1 r₂ h2 heq; dsimp only at heq
          simp only [mem_coe, mem_filter, mem_range] at h1 h2; omega
        have hrew : ∑ r ∈ (range L).filter (fun r => 4 ≤ L - r), C_D / Real.sqrt (((L - r - 2 : ℕ) : ℝ)) =
            C_D * ∑ m ∈ ((range L).filter (fun r => 4 ≤ L - r)).image (fun r => L - r - 2),
              (Real.sqrt (m : ℝ))⁻¹ := by
          rw [Finset.sum_image hinj, mul_sum]
          refine sum_congr rfl fun r _ => div_eq_mul_inv _ _
        rw [hrew]
        have hsub : ((range L).filter (fun r => 4 ≤ L - r)).image (fun r => L - r - 2) ⊆ Icc 1 L := by
          intro m hm; obtain ⟨r, hr, rfl⟩ := mem_image.1 hm
          simp only [mem_filter, mem_range] at hr; exact mem_Icc.2 ⟨by omega, by omega⟩
        calc C_D * ∑ m ∈ ((range L).filter (fun r => 4 ≤ L - r)).image (fun r => L - r - 2), (Real.sqrt (m : ℝ))⁻¹
            ≤ C_D * ∑ m ∈ Icc 1 L, (Real.sqrt (m : ℝ))⁻¹ :=
              mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) hCD0
          _ ≤ C_D * (2 * Real.sqrt (L : ℝ)) := mul_le_mul_of_nonneg_left (sum_inv_sqrt_le L) hCD0
          _ = 2 * C_D * Real.sqrt (L : ℝ) := by ring
      have hsqL1 : (1 : ℝ) ≤ Real.sqrt (L : ℝ) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by exact_mod_cast hL)
      nlinarith
    have hL_part : ∑ t ∈ range N, g (L - t % L) ≤ (3 + 2 * C_D) * ((z'.length : ℝ) / Real.sqrt (L : ℝ)) := by
      rw [hNdef, hblk_eq]
      have hsqLpos : 0 < Real.sqrt (L : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < L by omega))
      have hqL : (q : ℝ) * Real.sqrt (L : ℝ) ≤ (z'.length : ℝ) / Real.sqrt (L : ℝ) := by
        rw [le_div_iff₀ hsqLpos, mul_assoc, Real.mul_self_sqrt (by positivity)]
        have : q * L ≤ z'.length := by rw [mul_comm]; exact hN_le
        exact_mod_cast this
      calc (q : ℝ) * ∑ r ∈ range L, g (L - r)
          ≤ (q : ℝ) * ((3 + 2 * C_D) * Real.sqrt (L : ℝ)) := mul_le_mul_of_nonneg_left hone_blk (Nat.cast_nonneg q)
        _ = (3 + 2 * C_D) * ((q : ℝ) * Real.sqrt (L : ℝ)) := by ring
        _ ≤ (3 + 2 * C_D) * ((z'.length : ℝ) / Real.sqrt (L : ℝ)) := by gcongr
    linarith
  calc ∑ t ∈ range N, SCHeat.thetaInf d S_sh lam_base (L * (t / L + 1)) (z'.take t)
      ≤ ∑ t ∈ range N, (f_glob t + f_blk t) := sum_le_sum hpt
    _ = (∑ t ∈ range N, f_glob t) + ∑ t ∈ range N, f_blk t := sum_add_distrib
    _ ≤ (3 + C_D / (1 - rhoC d)) + ((3 + 2 * C_D) * ((z'.length : ℝ) / Real.sqrt (L : ℝ)) +
          C_D * ((z'.length : ℝ) / Real.sqrt (R : ℝ))) := add_le_add hsum_glob hsum_blk
    _ ≤ C_θ * (((z'.length : ℝ) / Real.sqrt (L : ℝ)) + ((z'.length : ℝ) / Real.sqrt (R : ℝ)) + 1) := by
        have h1 : 3 + 2 * C_D ≤ C_θ := le_max_left _ _
        have h2 : 3 + C_D / (1 - rhoC d) ≤ C_θ := le_max_right _ _
        have h3 : C_D ≤ C_θ := by linarith
        nlinarith [show (0 : ℝ) ≤ (z'.length : ℝ) / Real.sqrt (L : ℝ) by positivity,
          show (0 : ℝ) ≤ (z'.length : ℝ) / Real.sqrt (R : ℝ) by positivity]

/-- **Interval defect-sum bound (`C_suf`, depends only on `d`)**: for any `p ≤ q ≤ l` along
`s ∈ level (trunc1 S l (lev (l + 1) Iocc)) l`. -/
lemma sum_thetaInf_Ico {d : ℕ} (hd : 2 ≤ d) :
    ∃ C_suf : ℝ, 0 ≤ C_suf ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      ∀ {R : ℕ}, 4 ≤ R →
      ∀ (sl : Walks.SlotLabel G d) {lamLo M : ℝ} {lam : V → ℝ} {O I : Finset V} {r : V}
        {sp : List V}, (∀ v, v ∉ O → lam v = lamc d) → 0 < lamLo →
        BatchTreeSpec G d lamLo lam O R M I r sp →
        ∀ (σ : V → Bool) (v0 : Wd d) (l : ℕ),
          let S := SCHeat.shiftS (freeS G d sl lam I r σ) v0
          let lamT := SCHeat.shiftL (fun w => lam (wlab G d sl r w)) v0
          let Iocc := ((occW G d sl lam I r σ).filter (fun γ => v0 <+: γ)).image (fun γ => γ.drop v0.length)
          let T1 := SCHeat.trunc1 S l (SCHeat.lev (l + 1) Iocc)
          ∀ s ∈ SCHeat.level T1 l, ∀ p q : ℕ, p ≤ q → q ≤ l →
            ∑ t' ∈ Ico p q, SCHeat.thetaInf d T1 lamT l (s.take t') ≤
              C_suf * (Real.sqrt (((q - p : ℕ) : ℝ)) + ((q - p : ℕ) : ℝ) / Real.sqrt (R : ℝ) + 1) := by
  obtain ⟨C_D, hCD0, hmaster⟩ := thetaInf_batch_bound hd
  have hρpos := rhoC_pos hd
  have hρlt1 := rhoC_lt_one hd
  set C_suf : ℝ := max (2 * C_D) (6 + C_D / (1 - rhoC d)) with hCsdef
  refine ⟨C_suf, by positivity, fun V _ _ G _ {R} hR sl {lamLo M lam O I r sp} hcrit hlo hspec σ v0 l => ?_⟩
  dsimp only
  intro s hs p q hpq hql
  set S0 := freeS G d sl lam I r σ with hS0def
  set S := SCHeat.shiftS S0 v0 with hSdef
  set lamT := SCHeat.shiftL (fun w => lam (wlab G d sl r w)) v0 with hlTdef
  set Iocc := ((occW G d sl lam I r σ).filter (fun γ => v0 <+: γ)).image (fun γ => γ.drop v0.length) with hIoccdef
  set T1 := SCHeat.trunc1 S l (SCHeat.lev (l + 1) Iocc) with hT1def
  have hsT1 : s ∈ T1 := (mem_filter.1 hs).1
  have hslen : s.length = l := (mem_filter.1 hs).2
  have hsS : s ∈ S := (mem_filter.1 (mem_filter.1 hsT1).1).1
  have hTF : TruncFull S T1 (l - 1) := by
    refine ⟨fun w hw => (mem_filter.1 (mem_filter.1 hw).1).1, fun w hw hlen => ?_⟩
    simp only [hT1def, SCHeat.trunc1, mem_filter]
    refine ⟨⟨hw, by omega⟩, fun u hu hdl => ?_⟩
    simp only [SCHeat.lev, mem_filter] at hu
    have := congrArg List.length hdl
    simp [hu.2] at this; omega
  have hlamT : ∀ w ∈ T1, 0 ≤ lamT w ∧ lamT w ≤ lamc d := fun w hw =>
    freeS_lam_bounds G hd sl hlo hspec.tree σ _ ((mem_shiftS_iff S0 v0 w).1 (hTF.1 hw))
  set sp_w := pword G d sl sp with hspwdef
  set e_sp := sp_w.length - v0.length with hespdef
  set f_bad : ℕ → ℝ := fun t' =>
    if t' = 0 ∨ t' = e_sp ∨ t' + 1 = e_sp ∨ l - t' < 4 then 1 else 0
  set f_good : ℕ → ℝ := fun t' =>
    (if t' + 4 ≤ l then C_D / Real.sqrt (((l - t' - 2 : ℕ) : ℝ)) else 0) +
    C_D / Real.sqrt (R : ℝ) +
    (if t' < e_sp then C_D * (rhoC d) ^ (e_sp - t') else 0)
  have hpt : ∀ t' ∈ Ico p q, SCHeat.thetaInf d T1 lamT l (s.take t') ≤ f_bad t' + f_good t' := by
    intro t' ht'
    have h1 := thetaInf_le_one hd T1 lamT hlamT l (s.take t')
    have hfg0 : 0 ≤ f_good t' := by unfold f_good; split_ifs <;> positivity
    by_cases hbad : t' = 0 ∨ t' = e_sp ∨ t' + 1 = e_sp ∨ l - t' < 4
    · have : 1 ≤ f_bad t' := by unfold f_bad; rw [if_pos hbad]
      linarith
    · push Not at hbad
      have hm := hmaster V G hR sl hcrit hlo hspec σ v0 hTF s hsS (le_of_eq hslen.symm) t'
        (by omega) (by omega) hbad.2.1 hbad.2.2.1
      rw [← hspwdef, ← hespdef] at hm
      refine hm.trans ?_
      unfold f_bad f_good
      rw [if_neg (show ¬ (t' = 0 ∨ t' = e_sp ∨ t' + 1 = e_sp ∨ l - t' < 4) by omega),
        if_pos (show t' + 4 ≤ l by omega), zero_add]
      by_cases hte : t' < e_sp
      · rw [if_pos hte]
        by_cases hvp : v0 <+: sp_w
        · rw [if_pos ⟨hvp, hte⟩]; ring_nf; linarith
        · rw [if_neg (fun h => hvp h.1)]; ring_nf
          linarith [mul_nonneg hCD0 (pow_nonneg hρpos.le (e_sp - t'))]
      · rw [if_neg hte, if_neg (fun h => hte h.2)]; ring_nf; linarith
  have hbad_sum : ∑ t' ∈ Ico p q, f_bad t' ≤ 6 := by
    have hle : ∀ t' ∈ Ico p q, f_bad t' ≤
        (if t' = 0 then (1 : ℝ) else 0) + (if t' = e_sp then (1 : ℝ) else 0) +
        (if t' = e_sp - 1 then (1 : ℝ) else 0) + (if t' = l - 1 then (1 : ℝ) else 0) +
        (if t' = l - 2 then (1 : ℝ) else 0) + (if t' = l - 3 then (1 : ℝ) else 0) := fun t' ht' => by
      have := (mem_Ico.1 ht').2
      unfold f_bad; split_ifs <;> first | (exfalso; omega) | norm_num
    refine (sum_le_sum hle).trans ?_
    simp only [sum_add_distrib]
    have hs1 : ∀ a : ℕ, ∑ t' ∈ Ico p q, (if t' = a then (1 : ℝ) else 0) ≤ 1 := fun a => by
      rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
    linarith [hs1 0, hs1 e_sp, hs1 (e_sp - 1), hs1 (l - 1), hs1 (l - 2), hs1 (l - 3)]
  have hgood_sum : ∑ t' ∈ Ico p q, f_good t' ≤
      2 * C_D * Real.sqrt (((q - p : ℕ) : ℝ)) + C_D * (((q - p : ℕ) : ℝ) / Real.sqrt (R : ℝ)) +
        C_D / (1 - rhoC d) := by
    unfold f_good
    rw [sum_add_distrib, sum_add_distrib]
    have h1 : ∑ t' ∈ Ico p q, (if t' + 4 ≤ l then C_D / Real.sqrt (((l - t' - 2 : ℕ) : ℝ)) else 0) ≤
        2 * C_D * Real.sqrt (((q - p : ℕ) : ℝ)) := by
      set q' := min q (l - 3) with hq'def
      have hflt_sub : (Ico p q).filter (fun t' => t' + 4 ≤ l) ⊆ Ico p q' := by
        intro t' ht'; simp only [mem_filter, mem_Ico] at ht' ⊢; omega
      rw [← Finset.sum_filter]
      calc ∑ t' ∈ (Ico p q).filter (fun t' => t' + 4 ≤ l), C_D / Real.sqrt (((l - t' - 2 : ℕ) : ℝ))
          ≤ ∑ t' ∈ Ico p q', C_D / Real.sqrt (((l - t' - 2 : ℕ) : ℝ)) :=
            sum_le_sum_of_subset_of_nonneg hflt_sub (fun _ _ _ => by positivity)
        _ ≤ ∑ t' ∈ Ico p q', C_D * (Real.sqrt (((q' - t' : ℕ) : ℝ)))⁻¹ := by
            refine sum_le_sum fun t' ht' => ?_
            have := (mem_Ico.1 ht').2
            rw [div_eq_mul_inv]
            refine mul_le_mul_of_nonneg_left ?_ hCD0
            exact inv_anti₀ (Real.sqrt_pos.2 (by exact_mod_cast (show 0 < q' - t' by omega)))
              (Real.sqrt_le_sqrt (by exact_mod_cast (show q' - t' ≤ l - t' - 2 by omega)))
        _ = C_D * ∑ t' ∈ Ico p q', (Real.sqrt (((q' - t' : ℕ) : ℝ)))⁻¹ := (mul_sum _ _ _).symm
        _ ≤ C_D * ∑ m ∈ Icc 1 (q - p), (Real.sqrt (m : ℝ))⁻¹ := by
            refine mul_le_mul_of_nonneg_left ?_ hCD0
            have hinj : Set.InjOn (fun t' => q' - t') (Ico p q' : Set ℕ) := fun t₁ h1 t₂ h2 heq => by
              dsimp only at heq; simp only [mem_coe, mem_Ico] at h1 h2; omega
            rw [← Finset.sum_image (f := fun m : ℕ => (Real.sqrt (m : ℝ))⁻¹) hinj]
            refine sum_le_sum_of_subset_of_nonneg (fun m hm => ?_) (fun _ _ _ => by positivity)
            obtain ⟨t', ht', rfl⟩ := mem_image.1 hm
            simp only [mem_Ico] at ht'; exact mem_Icc.2 ⟨by omega, by omega⟩
        _ ≤ C_D * (2 * Real.sqrt (((q - p : ℕ) : ℝ))) := mul_le_mul_of_nonneg_left (sum_inv_sqrt_le (q - p)) hCD0
        _ = 2 * C_D * Real.sqrt (((q - p : ℕ) : ℝ)) := by ring
    have h2 : ∑ _t' ∈ Ico p q, C_D / Real.sqrt (R : ℝ) = C_D * (((q - p : ℕ) : ℝ) / Real.sqrt (R : ℝ)) := by
      simp only [sum_const, Nat.card_Ico, nsmul_eq_mul]; ring
    have h3 : ∑ t' ∈ Ico p q, (if t' < e_sp then C_D * (rhoC d) ^ (e_sp - t') else 0) ≤
        C_D / (1 - rhoC d) := by
      rw [← Finset.sum_filter]
      have hsub : (Ico p q).filter (fun t' => t' < e_sp) ⊆ range e_sp := fun t' ht' =>
        mem_range.2 (mem_filter.1 ht').2
      calc ∑ t' ∈ (Ico p q).filter (fun t' => t' < e_sp), C_D * (rhoC d) ^ (e_sp - t')
          ≤ ∑ t' ∈ range e_sp, C_D * (rhoC d) ^ (e_sp - t') :=
            sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ = C_D * ∑ t' ∈ range e_sp, (rhoC d) ^ (e_sp - t') := (mul_sum _ _ _).symm
        _ ≤ C_D * ∑ k ∈ range (e_sp + 1), (rhoC d) ^ k := by
            refine mul_le_mul_of_nonneg_left ?_ hCD0
            have hinj : Set.InjOn (fun t' => e_sp - t') (range e_sp : Set ℕ) := fun t₁ h1 t₂ h2 heq => by
              dsimp only at heq; simp at h1 h2; omega
            rw [← Finset.sum_image (f := fun k => (rhoC d) ^ k) hinj]
            refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) (fun _ _ _ => pow_nonneg hρpos.le _)
            obtain ⟨t', ht', rfl⟩ := mem_image.1 hk; exact mem_range.2 (by simp at ht'; omega)
        _ ≤ C_D * (1 - rhoC d)⁻¹ := mul_le_mul_of_nonneg_left (geom_sum_le_inv hρpos.le hρlt1 _) hCD0
        _ = C_D / (1 - rhoC d) := (div_eq_mul_inv _ _).symm
    linarith
  calc ∑ t' ∈ Ico p q, SCHeat.thetaInf d T1 lamT l (s.take t')
      ≤ ∑ t' ∈ Ico p q, (f_bad t' + f_good t') := sum_le_sum hpt
    _ = (∑ t' ∈ Ico p q, f_bad t') + ∑ t' ∈ Ico p q, f_good t' := sum_add_distrib
    _ ≤ 6 + (2 * C_D * Real.sqrt (((q - p : ℕ) : ℝ)) + C_D * (((q - p : ℕ) : ℝ) / Real.sqrt (R : ℝ)) +
          C_D / (1 - rhoC d)) := add_le_add hbad_sum hgood_sum
    _ ≤ C_suf * (Real.sqrt (((q - p : ℕ) : ℝ)) + ((q - p : ℕ) : ℝ) / Real.sqrt (R : ℝ) + 1) := by
        have h1 : 2 * C_D ≤ C_suf := le_max_left _ _
        have h2 : 6 + C_D / (1 - rhoC d) ≤ C_suf := le_max_right _ _
        have h3 : C_D ≤ C_suf := by linarith
        nlinarith [Real.sqrt_nonneg (((q - p : ℕ) : ℝ)),
          show (0 : ℝ) ≤ ((q - p : ℕ) : ℝ) / Real.sqrt (R : ℝ) by positivity]

end defectBoundsGlobal

section defectBounds2

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-! ### 5.3 Exact `fwdOcc` representation on `trunc1`, erase-diff, and Lemma C passing step -/

/-- Exact identity: on a `RegAnchor` subtree, `occMsg` in `trunc1 S l (lev (l + 1) Iocc)` equals
`SCLarge.fwdOcc G d σ (min (l - |u| + 1) D_y) p_y y` (`overlap.md:94`). -/
lemma occMsg_trunc1_eq_fwdOcc {d R : ℕ} (hd : 2 ≤ d) (sl : Walks.SlotLabel G d)
    {lamLo M : ℝ} {lam : V → ℝ} {O I : Finset V} {r : V} {sp : List V}
    (hlam0 : ∀ v, 0 ≤ lam v) (hcrit : ∀ v, v ∉ O → lam v = lamc d) (hlo : 0 < lamLo)
    (hspec : BatchTreeSpec G d lamLo lam O R M I r sp)
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) (v0 : Wd d) (l : ℕ) :
    let S := SCHeat.shiftS (freeS G d sl lam I r σ) v0
    let lamT := SCHeat.shiftL (fun w => lam (wlab G d sl r w)) v0
    let Iocc := ((occW G d sl lam I r σ).filter (fun γ => v0 <+: γ)).image (fun γ => γ.drop v0.length)
    let T1 := SCHeat.trunc1 S l (SCHeat.lev (l + 1) Iocc)
    ∀ (m : ℕ) (u : Wd d) (γ : List V) (p_y : V) (D_y : ℕ),
      u.length ≤ l → γ ∈ ipath G I r → pword G d sl γ = v0 ++ u →
      RegAnchor G d O R I (γ.getLastD r) p_y D_y →
      r ∉ fwdSet G p_y (γ.getLastD r) D_y →
      min (l - u.length + 1) D_y = m →
      occMsg T1 lamT u = SCLarge.fwdOcc G d σ m p_y (γ.getLastD r) := by
  dsimp only
  set S0 := freeS G d sl lam I r σ with hS0def
  set S := SCHeat.shiftS S0 v0 with hSdef
  set lamT := SCHeat.shiftL (fun w => lam (wlab G d sl r w)) v0 with hlTdef
  set Iocc := ((occW G d sl lam I r σ).filter (fun γ => v0 <+: γ)).image (fun γ => γ.drop v0.length) with hIoccdef
  set T1 := SCHeat.trunc1 S l (SCHeat.lev (l + 1) Iocc) with hT1def
  have hlamT : ∀ w ∈ T1, 0 ≤ lamT w := fun w hw =>
    (freeS_lam_bounds G hd sl hlo hspec.tree σ _
      ((mem_shiftS_iff S0 v0 w).1 (mem_filter.1 (mem_filter.1 hw).1).1)).1
  intro m
  induction m with
  | zero => intro u γ p_y D_y _ _ _ ha _ hmin; have := ha.1; omega
  | succ m' ih =>
    intro u γ p_y D_y hu_le hγ hpw ha hr_out hmin
    set y := γ.getLastD r with hydef
    have hrc := regAnchor_word_children G hd sl hcrit hspec hγ ha hr_out σ
    have hlam_u : lamT u = lamc d := by
      change lam (wlab G d sl r (v0 ++ u)) = lamc d; rw [← hpw]; exact hrc.1
    rw [SCHeat.tree_rec T1 lamT hlamT u]
    cases m' with
    | zero =>
      -- Base case `min (l - u.length + 1) D_y = 1`: `u` has no children in `T1`, and
      -- `u ∈ T1 ↔ ∀ z ∈ kidsF G p_y y, σ z = false`!
      have hno_ch : ∀ c : Fin (d + 1), u ++ [c] ∉ T1 := fun c hc => by
        rcases eq_or_lt_of_le (show 1 ≤ D_y from ha.1) with hD1 | hD2
        · have hcS0 : v0 ++ u ++ [c] ∈ S0 := by
            rw [List.append_assoc]; exact (mem_shiftS_iff S0 v0 _).1 (mem_filter.1 (mem_filter.1 hc).1).1
          rw [← hpw] at hcS0
          exact (hrc.2.2.1 hD1.symm).2 c hcS0
        · have hu_eq : u.length = l := by omega
          have hle := (mem_filter.1 (mem_filter.1 hc).1).2
          simp [hu_eq] at hle
      have hch0 : ∀ c : Fin (d + 1), occMsg T1 lamT (u ++ [c]) = 0 := fun c => by
        rw [SCHeat.tree_rec T1 lamT hlamT, if_neg (hno_ch c)]
      have hu_iff : u ∈ T1 ↔ ∀ z ∈ kidsF G p_y y, σ z = false := by
        rcases eq_or_lt_of_le (show 1 ≤ D_y from ha.1) with hD1 | hD2
        · have h1 := hrc.2.2.1 hD1.symm
          simp only [hT1def, SCHeat.trunc1, mem_filter]
          constructor
          · rintro ⟨⟨huS, _⟩, _⟩
            exact h1.1.1 (by rw [hpw]; exact (mem_shiftS_iff S0 v0 u).1 huS)
          · intro hall0
            refine ⟨⟨(mem_shiftS_iff S0 v0 u).2 (hpw ▸ h1.1.2 hall0), hu_le⟩, fun s hs hdl => ?_⟩
            simp only [SCHeat.lev, mem_filter] at hs
            obtain ⟨hsS0, _⟩ := (mem_Iocc_iff G sl lam I r σ v0 s).1 hs.1
            have hsne : s ≠ [] := by intro h; rw [h] at hs; simp at hs
            have hsp : u ++ [s.getLast hsne] = s := by rw [← hdl, List.dropLast_append_getLast hsne]
            rw [← hsp, ← List.append_assoc, ← hpw] at hsS0
            exact h1.2 (s.getLast hsne) hsS0
        · have hu_eq : u.length = l := by omega
          have h2 := hrc.2.1 hD2
          have huS : u ∈ S := (mem_shiftS_iff S0 v0 u).2 (hpw ▸ h2.1)
          simp only [hT1def, SCHeat.trunc1, mem_filter, huS, hu_le, and_self, true_and]
          constructor
          · intro hpin z hz
            by_contra hnz
            have hzt : σ z = true := by cases h : σ z <;> simp_all
            obtain ⟨hγz, hpz, ha_z, _⟩ := h2.2 z hz
            have hzS0 : pword G d sl (γ ++ [z]) ∈ S0 := by
              rw [hS0def, mem_freeS_iff]
              refine ⟨γ ++ [z], hγz, ⟨by simp [hcrit z (regAnchor_not_mem_O G ha_z)]; exact lamc_pos hd,
                fun w' hadj_w' _ => (hcMu_pos_indep G hlam0 hσ).2.2 z w' (by simpa using hadj_w') hzt⟩, rfl⟩
            rw [hpz, hpw, List.append_assoc] at hzS0
            have hlab_z : wlab G d sl r (v0 ++ (u ++ [sl.slot y z])) = z := by
              rw [← List.append_assoc, ← hpw, ← hpz,
                wlab_pword G d sl ((mem_ipath G).1 hγz).1.1 ((mem_ipath G).1 hγz).1.2.2]; simp
            have hmemI : u ++ [sl.slot y z] ∈ Iocc :=
              (mem_Iocc_iff G sl lam I r σ v0 _).2 ⟨(List.append_assoc v0 u _).symm ▸ hzS0, hlab_z.symm ▸ hzt⟩
            exact hpin (u ++ [sl.slot y z]) (by simp only [SCHeat.lev, mem_filter]; exact ⟨hmemI, by simp [hu_eq]⟩) (by simp)
          · intro hall0 s hs hdl
            simp only [SCHeat.lev, mem_filter] at hs
            obtain ⟨hsS0, hsσ⟩ := (mem_Iocc_iff G sl lam I r σ v0 s).1 hs.1
            have hsne : s ≠ [] := by intro h; rw [h] at hs; simp at hs
            have hsp : u ++ [s.getLast hsne] = s := by rw [← hdl, List.dropLast_append_getLast hsne]
            have hcS0 : pword G d sl γ ++ [s.getLast hsne] ∈ S0 := by
              rw [hpw, List.append_assoc, hsp]; exact hsS0
            obtain ⟨_, z, hz, hc_eq, hpz⟩ := hrc.2.2.2 (s.getLast hsne) hcS0
            have hγz := (h2.2 z hz).1
            have hlab_s : wlab G d sl r (v0 ++ s) = z := by
              rw [← hsp, ← List.append_assoc, ← hpw, ← hpz,
                wlab_pword G d sl ((mem_ipath G).1 hγz).1.1 ((mem_ipath G).1 hγz).1.2.2]; simp
            rw [hlab_s] at hsσ
            have := hall0 z hz; simp [hsσ] at this
      by_cases hall : ∀ z ∈ kidsF G p_y y, σ z = false
      · rw [if_pos (hu_iff.2 hall), hlam_u]
        have hprod : ∏ w ∈ (G.neighborFinset y).erase p_y, (1 - SCPositive.spinR σ w) = 1 :=
          Finset.prod_eq_one fun w hw => by simp [SCPositive.spinR, hall w hw]
        unfold parOcc SCLarge.fwdOcc
        simp only [SCLarge.fwdOcc, hch0, sub_zero, Finset.prod_const_one, mul_one]
        rw [hprod]; simp
      · rw [if_neg (fun h => hall (hu_iff.1 h))]
        push Not at hall
        obtain ⟨z₀, hz₀, hne⟩ := hall
        have hzt : σ z₀ = true := by cases h : σ z₀ <;> simp_all
        have hprod : ∏ w ∈ (G.neighborFinset y).erase p_y, (1 - SCPositive.spinR σ w) = 0 :=
          Finset.prod_eq_zero hz₀ (by simp [SCPositive.spinR, hzt])
        unfold SCLarge.fwdOcc; simp only [SCLarge.fwdOcc]; rw [hprod]; simp
    | succ m'' =>
      -- Inductive step `min (l - u.length + 1) D_y = m'' + 2`: `u.length < l` and `2 ≤ D_y`, so `u ∈ T1`!
      have hu_lt : u.length < l := by omega
      have hD2 : 2 ≤ D_y := by omega
      have h2 := hrc.2.1 hD2
      have huT1 : u ∈ T1 := by
        simp only [hT1def, SCHeat.trunc1, mem_filter]
        refine ⟨⟨(mem_shiftS_iff S0 v0 u).2 (hpw ▸ h2.1), le_of_lt hu_lt⟩, fun s hs hdl => ?_⟩
        simp only [SCHeat.lev, mem_filter] at hs
        have := congrArg List.length hdl; simp [hs.2] at this; omega
      rw [if_pos huT1, hlam_u]
      unfold parOcc SCLarge.fwdOcc
      set KF := kidsF G p_y y with hKFdef
      let f : V → Fin (d + 1) := fun z => sl.slot y z
      have hfinj : Set.InjOn f (KF : Set V) := fun z₁ hz₁ z₂ hz₂ heq =>
        sl.inj ((SimpleGraph.mem_neighborFinset G y z₁).1 (mem_erase.1 hz₁).2)
          ((SimpleGraph.mem_neighborFinset G y z₂).1 (mem_erase.1 hz₂).2) heq
      have hsub_prod : ∏ c : Fin (d + 1), (1 - occMsg T1 lamT (u ++ [c])) =
          ∏ c ∈ KF.image f, (1 - occMsg T1 lamT (u ++ [c])) := by
        symm
        refine Finset.prod_subset (subset_univ _) fun c _ hc => ?_
        have hnotT1 : u ++ [c] ∉ T1 := fun h => by
          have hcS0 : pword G d sl γ ++ [c] ∈ S0 := by
            rw [hpw, List.append_assoc]
            exact (mem_shiftS_iff S0 v0 _).1 (mem_filter.1 (mem_filter.1 h).1).1
          obtain ⟨_, z, hz, rfl, _⟩ := hrc.2.2.2 c hcS0
          exact hc (mem_image.2 ⟨z, hz, rfl⟩)
        rw [SCHeat.tree_rec T1 lamT hlamT, if_neg hnotT1, sub_zero]
      have hprod_eq : ∏ c : Fin (d + 1), (1 - occMsg T1 lamT (u ++ [c])) =
          ∏ z ∈ KF, (1 - SCLarge.fwdOcc G d σ (m'' + 1) y z) := by
        rw [hsub_prod, Finset.prod_image hfinj]
        refine Finset.prod_congr rfl fun z hz => ?_
        obtain ⟨hγz, hpz, ha_z, hr_z⟩ := h2.2 z hz
        have hih := ih (u ++ [f z]) (γ ++ [z]) y (D_y - 1) (by simp; omega) hγz
          (by rw [hpz, hpw, List.append_assoc])
          (by rw [getLastD_append_singleton]; exact ha_z)
          (by rw [getLastD_append_singleton]; exact hr_z)
          (by simp; omega)
        rw [getLastD_append_singleton] at hih
        rw [hih]
      rw [hprod_eq, hKFdef]; rfl

/-- Exact posterior identity: 2-line corollary of `occMsg_trunc1_eq_fwdOcc` via `truncPin_trunc1_eq`. -/
lemma postMsg_trunc1_eq_fwdOcc {d R : ℕ} (hd : 2 ≤ d) (sl : Walks.SlotLabel G d)
    {lamLo M : ℝ} {lam : V → ℝ} {O I : Finset V} {r : V} {sp : List V}
    (hlam0 : ∀ v, 0 ≤ lam v) (hcrit : ∀ v, v ∉ O → lam v = lamc d) (hlo : 0 < lamLo)
    (hspec : BatchTreeSpec G d lamLo lam O R M I r sp)
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) (v0 : Wd d) {l : ℕ} (hl1 : 1 ≤ l)
    {u : Wd d} (hu_lt : u.length < l) {γ : List V} (hγ : γ ∈ ipath G I r)
    (hpw : pword G d sl γ = v0 ++ u) {p_y : V} {D_y : ℕ}
    (ha : RegAnchor G d O R I (γ.getLastD r) p_y D_y)
    (hr_out : r ∉ fwdSet G p_y (γ.getLastD r) D_y) :
    let S := SCHeat.shiftS (freeS G d sl lam I r σ) v0
    let lamT := SCHeat.shiftL (fun w => lam (wlab G d sl r w)) v0
    let Iocc := ((occW G d sl lam I r σ).filter (fun γ => v0 <+: γ)).image (fun γ => γ.drop v0.length)
    let T1 := SCHeat.trunc1 S l (SCHeat.lev (l + 1) Iocc)
    SCHeat.postMsg T1 lamT l (SCHeat.lev l Iocc) u =
      SCLarge.fwdOcc G d σ (min (l - u.length) D_y) p_y (γ.getLastD r) := by
  dsimp only
  unfold SCHeat.postMsg
  rw [if_neg (ne_of_lt hu_lt), truncPin_trunc1_eq _ _ hl1]
  have h1 := occMsg_trunc1_eq_fwdOcc G hd sl hlam0 hcrit hlo hspec hσ v0 (l - 1)
    (min (l - u.length) D_y) u γ p_y D_y (by omega) hγ hpw ha hr_out (by omega)
  rwa [Nat.sub_add_cancel hl1] at h1

/-- Erasing `z` from `lev l Iocc` changes `thetaB` at depth `1 ≤ t' ≤ l - 2` by at most
`2 * am_A0 d * (rhoC d) ^ (l - 2 - t')` (`occMsg_erase_single_diff`). -/
lemma thetaB_erase_le {d : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (sl : Walks.SlotLabel G d) {lamLo : ℝ} (hlo : 0 < lamLo) {lam : V → ℝ}
    {I : Finset V} {r : V} (hT : TreeReg G d lamLo lam I r) (σ : V → Bool) (v0 : Wd d)
    {l : ℕ} (z : Wd d) (hzlen : z.length = l) (u : Wd d) (hu1 : 1 ≤ u.length) (hu2 : u.length + 2 ≤ l) :
    let S := SCHeat.shiftS (freeS G d sl lam I r σ) v0
    let lamT := SCHeat.shiftL (fun w => lam (wlab G d sl r w)) v0
    let Iocc := ((occW G d sl lam I r σ).filter (fun γ => v0 <+: γ)).image (fun γ => γ.drop v0.length)
    let T1 := SCHeat.trunc1 S l (SCHeat.lev (l + 1) Iocc)
    SCHeat.thetaB d T1 lamT l ((SCHeat.lev l Iocc).erase z) u ≤
      SCHeat.thetaB d T1 lamT l (SCHeat.lev l Iocc) u +
        2 * am_A0 d * (rhoC d) ^ (l - 2 - u.length) := by
  dsimp only
  set S0 := freeS G d sl lam I r σ with hS0def
  set S := SCHeat.shiftS S0 v0 with hSdef
  set lamT := SCHeat.shiftL (fun w => lam (wlab G d sl r w)) v0 with hlTdef
  set Iocc := ((occW G d sl lam I r σ).filter (fun γ => v0 <+: γ)).image (fun γ => γ.drop v0.length) with hIoccdef
  set T1 := SCHeat.trunc1 S l (SCHeat.lev (l + 1) Iocc) with hT1def
  set Tp1 := SCHeat.truncPin T1 l ((SCHeat.lev l Iocc).erase z) with hTp1def
  set Tp2 := SCHeat.truncPin T1 l (SCHeat.lev l Iocc) with hTp2def
  have hsub : Tp2 ⊆ Tp1 := fun w hw => by
    simp only [hTp1def, hTp2def, SCHeat.truncPin, mem_filter] at hw ⊢
    exact ⟨hw.1, fun s hs => hw.2 s (mem_of_mem_erase hs)⟩
  have hlam1 : ∀ w ∈ Tp1, 0 ≤ lamT w ∧ lamT w ≤ lamc d := fun w hw =>
    freeS_lam_bounds G hd sl hlo hT σ _
      ((mem_shiftS_iff S0 v0 w).1 (mem_filter.1 (mem_filter.1 (mem_filter.1 (mem_filter.1 hw).1).1).1).1)
  have hbr1 : ∀ w ∈ Tp1, w ≠ [] → (univ.filter (fun c : Fin (d + 1) => w ++ [c] ∈ Tp1)).card ≤ d := by
    intro w hw hwne
    have hwS0 : v0 ++ w ∈ S0 :=
      (mem_shiftS_iff S0 v0 w).1 (mem_filter.1 (mem_filter.1 (mem_filter.1 (mem_filter.1 hw).1).1).1).1
    have hsub_f : univ.filter (fun c : Fin (d + 1) => w ++ [c] ∈ Tp1) ⊆
        univ.filter (fun c : Fin (d + 1) => (v0 ++ w) ++ [c] ∈ S0) := fun c hc => by
      simp only [mem_filter, mem_univ, true_and] at hc ⊢
      rw [List.append_assoc]
      exact (mem_shiftS_iff S0 v0 _).1 (mem_filter.1 (mem_filter.1 (mem_filter.1 (mem_filter.1 hc).1).1).1).1
    exact (card_le_card hsub_f).trans (freeS_branch G hdeg sl hT σ hwS0 (by intro h; simp [hwne] at h))
  have hdiff : ∀ w ∈ Tp1, w ∉ Tp2 → w = z.dropLast := by
    intro w hw1 hw2
    simp only [hTp1def, hTp2def, SCHeat.truncPin, mem_filter] at hw1 hw2
    push Not at hw2
    obtain ⟨s, hs, hdl⟩ := hw2 hw1.1
    by_cases hsz : s = z
    · rw [← hdl, hsz]
    · exact absurd hdl (hw1.2 s (mem_erase.2 ⟨hsz, hs⟩))
  obtain ⟨hnp, hpr⟩ := occMsg_erase_single_diff hd Tp1 Tp2 lamT hsub hlam1 hbr1 z.dropLast hdiff
  have hzd_len : z.dropLast.length = l - 1 := by simp [hzlen]
  unfold SCHeat.thetaB
  refine Finset.sup'_le _ _ fun u' hu' => ?_
  have hu'_len : 1 ≤ u'.length ∧ u'.length ≤ u.length + 1 := by
    rcases mem_insert.1 hu' with rfl | hkid
    · exact ⟨hu1, Nat.le_succ _⟩
    · obtain ⟨c, _, rfl⟩ := mem_image.1 hkid; exact ⟨by simp, by simp⟩
  have hpost_diff : |SCHeat.postMsg T1 lamT l ((SCHeat.lev l Iocc).erase z) u' -
      SCHeat.postMsg T1 lamT l (SCHeat.lev l Iocc) u'| ≤
      2 * am_A0 d * (rhoC d) ^ (l - 2 - u.length) := by
    unfold SCHeat.postMsg
    rw [if_neg (by omega), if_neg (by omega)]
    by_cases hp : u' <+: z.dropLast
    · refine (hpr u' hu'_len.1 hp).trans ?_
      rw [hzd_len]
      refine mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (rhoC_pos hd).le (rhoC_lt_one hd).le (by omega))
        (by linarith [cs_A0_pos hd])
    · rw [hnp u' hp, sub_self, abs_zero]
      exact mul_nonneg (by linarith [cs_A0_pos hd]) (pow_nonneg (rhoC_pos hd).le _)
  have hle_sup := Finset.le_sup' (f := fun w => max |occMsg T1 lamT w - (d : ℝ)⁻¹|
    |SCHeat.postMsg T1 lamT l (SCHeat.lev l Iocc) w - (d : ℝ)⁻¹|) hu'
  have h1 : |occMsg T1 lamT u' - (d : ℝ)⁻¹| ≤
      SCHeat.thetaB d T1 lamT l (SCHeat.lev l Iocc) u + 2 * am_A0 d * (rhoC d) ^ (l - 2 - u.length) := by
    have hnn : 0 ≤ 2 * am_A0 d * (rhoC d) ^ (l - 2 - u.length) :=
      mul_nonneg (by linarith [cs_A0_pos hd]) (pow_nonneg (rhoC_pos hd).le _)
    have : |occMsg T1 lamT u' - (d : ℝ)⁻¹| ≤ SCHeat.thetaB d T1 lamT l (SCHeat.lev l Iocc) u :=
      (le_max_left _ _).trans hle_sup
    linarith
  have h2 : |SCHeat.postMsg T1 lamT l ((SCHeat.lev l Iocc).erase z) u' - (d : ℝ)⁻¹| ≤
      SCHeat.thetaB d T1 lamT l (SCHeat.lev l Iocc) u + 2 * am_A0 d * (rhoC d) ^ (l - 2 - u.length) := by
    have htri := abs_sub_le (SCHeat.postMsg T1 lamT l ((SCHeat.lev l Iocc).erase z) u')
      (SCHeat.postMsg T1 lamT l (SCHeat.lev l Iocc) u') (d : ℝ)⁻¹
    have : |SCHeat.postMsg T1 lamT l (SCHeat.lev l Iocc) u' - (d : ℝ)⁻¹| ≤
        SCHeat.thetaB d T1 lamT l (SCHeat.lev l Iocc) u := (le_max_right _ _).trans hle_sup
    linarith
  exact max_le h1 h2

set_option maxHeartbeats 350000 in
/-- **Lemma C passing step (`thetaB_pass_step`)**: when all `2 * d` forward child tests at `u` pass,
`thetaB d T1 lamT l (lev l Iocc) u ≤ max 1 (d * lamc d) * ((1 + m₂)^2)⁻¹`. -/
lemma thetaB_pass_step {d R : ℕ} (hd : 2 ≤ d) (sl : Walks.SlotLabel G d)
    {lamLo M : ℝ} {lam : V → ℝ} {O I : Finset V} {r p_y : V} {D_y : ℕ} {sp : List V}
    (hlam0 : ∀ v, 0 ≤ lam v) (hcrit : ∀ v, v ∉ O → lam v = lamc d) (hlo : 0 < lamLo)
    (hspec : BatchTreeSpec G d lamLo lam O R M I r sp)
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) (v0 : Wd d) {l : ℕ}
    {u : Wd d} (hu2 : u.length + 2 ≤ l) {γ : List V} (hγ : γ ∈ ipath G I r)
    (hpw : pword G d sl γ = v0 ++ u) (ha : RegAnchor G d O R I (γ.getLastD r) p_y D_y)
    (hD2 : 2 ≤ D_y) (hr_out : r ∉ fwdSet G p_y (γ.getLastD r) D_y)
    (hpass : ∀ z ∈ kidsF G p_y (γ.getLastD r),
      tfail (SCProb.hcMu G lam) ⟨γ.getLastD r, z, regCut G d sl (γ.getLastD r) z (min (l - u.length) (D_y - 1)),
        min (l - u.length) (D_y - 1)⟩ σ = 0 ∧
      tfail (SCProb.hcMu G lam) ⟨γ.getLastD r, z, regCut G d sl (γ.getLastD r) z (min (l - u.length - 1) (D_y - 1)),
        min (l - u.length - 1) (D_y - 1)⟩ σ = 0) :
    let S := SCHeat.shiftS (freeS G d sl lam I r σ) v0
    let lamT := SCHeat.shiftL (fun w => lam (wlab G d sl r w)) v0
    let Iocc := ((occW G d sl lam I r σ).filter (fun γ => v0 <+: γ)).image (fun γ => γ.drop v0.length)
    let T1 := SCHeat.trunc1 S l (SCHeat.lev (l + 1) Iocc)
    SCHeat.thetaB d T1 lamT l (SCHeat.lev l Iocc) u ≤
      max 1 ((d : ℝ) * lamc d) * (((1 : ℝ) + (min (l - u.length - 1) (D_y - 1) : ℕ)) ^ 2)⁻¹ := by
  dsimp only
  set S0 := freeS G d sl lam I r σ with hS0def
  set S := SCHeat.shiftS S0 v0 with hSdef
  set lamT := SCHeat.shiftL (fun w => lam (wlab G d sl r w)) v0 with hlTdef
  set Iocc := ((occW G d sl lam I r σ).filter (fun γ => v0 <+: γ)).image (fun γ => γ.drop v0.length) with hIoccdef
  set T1 := SCHeat.trunc1 S l (SCHeat.lev (l + 1) Iocc) with hT1def
  set y := γ.getLastD r with hydef
  set m1 := min (l - u.length) (D_y - 1) with hm1def
  set m2 := min (l - u.length - 1) (D_y - 1) with hm2def
  set δ : ℝ := (((1 : ℝ) + (m2 : ℕ)) ^ 2)⁻¹ with hδdef
  have hδ0 : 0 ≤ δ := by positivity
  have hm2_le_m1 : m2 ≤ m1 := min_le_min (by omega) le_rfl
  have hm2_pos : 1 ≤ m2 := by omega
  have hm1_pos : 1 ≤ m1 := by omega
  have hrc := regAnchor_word_children G hd sl hcrit hspec hγ ha hr_out σ
  have h2 := hrc.2.1 hD2
  have hlamT1 : ∀ w ∈ T1, 0 ≤ lamT w ∧ lamT w ≤ lamc d := fun w hw =>
    freeS_lam_bounds G hd sl hlo hspec.tree σ _
      ((mem_shiftS_iff S0 v0 w).1 (mem_filter.1 (mem_filter.1 hw).1).1)
  set KF := kidsF G p_y y with hKFdef
  set Tch := KF.image (sl.slot y) with hTchdef
  have hTch_card : Tch.card = d := by
    rw [hTchdef, Finset.card_image_of_injOn (s := KF) (fun z₁ hz₁ z₂ hz₂ heq =>
      sl.inj ((SimpleGraph.mem_neighborFinset G y z₁).1 (mem_erase.1 hz₁).2)
        ((SimpleGraph.mem_neighborFinset G y z₂).1 (mem_erase.1 hz₂).2) heq),
      hKFdef, regAnchor_kidsF_card G ha]
  -- Bound every child `u ++ [c]` (`c ∈ Tch`) for both `occMsg` and `postMsg`!
  have hchild_b : ∀ c ∈ Tch,
      |occMsg T1 lamT (u ++ [c]) - (d : ℝ)⁻¹| ≤ δ ∧
      |SCHeat.postMsg T1 lamT l (SCHeat.lev l Iocc) (u ++ [c]) - (d : ℝ)⁻¹| ≤ δ := by
    intro c hc
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hc
    obtain ⟨hγz, hpz, ha_z, hr_z⟩ := h2.2 z hz
    have hocc_eq := occMsg_trunc1_eq_fwdOcc G hd sl hlam0 hcrit hlo hspec hσ v0 l m1
      (u ++ [sl.slot y z]) (γ ++ [z]) y (D_y - 1) (by simp; omega) hγz
      (by rw [hpz, hpw, List.append_assoc])
      (by rw [getLastD_append_singleton]; exact ha_z)
      (by rw [getLastD_append_singleton]; exact hr_z) (by simp [hm1def]; omega)
    have hpost_eq := postMsg_trunc1_eq_fwdOcc G hd sl hlam0 hcrit hlo hspec hσ v0 (l := l) (by omega)
      (u := u ++ [sl.slot y z]) (by simp; omega) hγz (by rw [hpz, hpw, List.append_assoc])
      (by rw [getLastD_append_singleton]; exact ha_z)
      (by rw [getLastD_append_singleton]; exact hr_z)
    simp only [getLastD_append_singleton, List.length_append, List.length_singleton] at hocc_eq hpost_eq
    have htf := hpass z hz
    have ht1 : |tval (SCProb.hcMu G lam) ⟨y, z, regCut G d sl y z m1, m1⟩ σ| ≤
        (((1 : ℝ) + (m1 : ℕ)) ^ 2)⁻¹ := by
      have := htf.1; unfold tfail at this; split_ifs at this with hlt
      · norm_num at this
      · exact not_lt.1 hlt
    have ht2 : |tval (SCProb.hcMu G lam) ⟨y, z, regCut G d sl y z m2, m2⟩ σ| ≤ δ := by
      have := htf.2; unfold tfail at this; split_ifs at this with hlt
      · norm_num at this
      · exact not_lt.1 hlt
    rw [tval_regCut_eq_fwdOcc G hd sl hlam0 hcrit ha_z hm1_pos (min_le_right _ _) hσ] at ht1
    rw [tval_regCut_eq_fwdOcc G hd sl hlam0 hcrit ha_z hm2_pos (min_le_right _ _) hσ] at ht2
    rw [← hydef] at ht1 ht2
    have hinv_le : (((1 : ℝ) + (m1 : ℕ)) ^ 2)⁻¹ ≤ δ := by
      rw [hδdef]; gcongr
    have hsub_eq : l - (u.length + 1) = l - u.length - 1 := by omega
    rw [hocc_eq, hpost_eq, hsub_eq, abs_sub_comm, abs_sub_comm (SCLarge.fwdOcc G d σ m2 y z)]
    exact ⟨ht1.trans hinv_le, ht2⟩
  -- For `c ∉ Tch`, `u ++ [c] ∉ T1` and `u ++ [c] ∉ truncPin T1 l (lev l Iocc)`, so both messages are `0`!
  have hchild_out : ∀ c ∉ Tch, occMsg T1 lamT (u ++ [c]) = 0 ∧
      SCHeat.postMsg T1 lamT l (SCHeat.lev l Iocc) (u ++ [c]) = 0 := by
    intro c hc
    have hnotS : u ++ [c] ∉ S := fun h => by
      have hcS0 : pword G d sl γ ++ [c] ∈ S0 := by
        rw [hpw, List.append_assoc]; exact (mem_shiftS_iff S0 v0 _).1 h
      obtain ⟨_, z, hz, rfl, _⟩ := hrc.2.2.2 c hcS0
      exact hc (mem_image.2 ⟨z, hz, rfl⟩)
    have hnotT1 : u ++ [c] ∉ T1 := fun h => hnotS (mem_filter.1 (mem_filter.1 h).1).1
    have hnotTp : u ++ [c] ∉ SCHeat.truncPin T1 l (SCHeat.lev l Iocc) := fun h =>
      hnotT1 (mem_filter.1 (mem_filter.1 h).1).1
    constructor
    · rw [SCHeat.tree_rec T1 lamT (fun w hw => (hlamT1 w hw).1), if_neg hnotT1]
    · unfold SCHeat.postMsg
      rw [if_neg (by simp; omega)]
      set Tp := SCHeat.truncPin T1 l (SCHeat.lev l Iocc)
      rw [SCHeat.tree_rec Tp lamT (fun w hw => (hlamT1 w (mem_filter.1 (mem_filter.1 hw).1).1).1),
        if_neg hnotTp]
  -- Apply `parOcc_crit_lip` to `u` for both `occMsg T1` and `postMsg T1`!
  have huS : u ∈ S := (mem_shiftS_iff S0 v0 u).2 (hpw ▸ h2.1)
  have huT1 : u ∈ T1 := by
    simp only [hT1def, SCHeat.trunc1, mem_filter]
    refine ⟨⟨huS, by omega⟩, fun s hs hdl => ?_⟩
    simp only [SCHeat.lev, mem_filter] at hs
    have := congrArg List.length hdl; simp [hs.2] at this; omega
  have huTp : u ∈ SCHeat.truncPin T1 l (SCHeat.lev l Iocc) := by
    simp only [SCHeat.truncPin, mem_filter]
    refine ⟨⟨huT1, by omega⟩, fun s hs hdl => ?_⟩
    simp only [SCHeat.lev, mem_filter] at hs
    have := congrArg List.length hdl; simp [hs.2] at this; omega
  have hlam_u : lamT u = lamc d := by
    change lam (wlab G d sl r (v0 ++ u)) = lamc d; rw [← hpw]; exact hrc.1
  have hu_occ : |occMsg T1 lamT u - (d : ℝ)⁻¹| ≤ (d : ℝ) * lamc d * δ := by
    rw [SCHeat.tree_rec T1 lamT (fun w hw => (hlamT1 w hw).1), if_pos huT1, hlam_u]
    refine parOcc_crit_lip hd Tch hTch_card _ (fun c => (occMsg_mem_beta hd T1 lamT hlamT1 _).1)
      (fun c => (occMsg_mem_beta hd T1 lamT hlamT1 _).2.trans (betaC_lt_one hd).le)
      (fun c hc => (hchild_out c hc).1) hδ0 (fun c hc => (hchild_b c hc).1)
  have hu_post : |SCHeat.postMsg T1 lamT l (SCHeat.lev l Iocc) u - (d : ℝ)⁻¹| ≤ (d : ℝ) * lamc d * δ := by
    unfold SCHeat.postMsg; rw [if_neg (by omega)]
    set Tp := SCHeat.truncPin T1 l (SCHeat.lev l Iocc)
    have hlamTp : ∀ w ∈ Tp, 0 ≤ lamT w ∧ lamT w ≤ lamc d := fun w hw =>
      hlamT1 w (mem_filter.1 (mem_filter.1 hw).1).1
    rw [SCHeat.tree_rec Tp lamT (fun w hw => (hlamTp w hw).1), if_pos huTp, hlam_u]
    refine parOcc_crit_lip hd Tch hTch_card _ (fun c => (occMsg_mem_beta hd Tp lamT hlamTp _).1)
      (fun c => (occMsg_mem_beta hd Tp lamT hlamTp _).2.trans (betaC_lt_one hd).le)
      (fun c hc => by
        have := (hchild_out c hc).2; unfold SCHeat.postMsg at this; rwa [if_neg (by simp; omega)] at this)
      hδ0 (fun c hc => by
        have := (hchild_b c hc).2; unfold SCHeat.postMsg at this; rwa [if_neg (by simp; omega)] at this)
  unfold SCHeat.thetaB
  refine Finset.sup'_le _ _ fun u' hu' => ?_
  rcases mem_insert.1 hu' with rfl | hkid
  · exact max_le (hu_occ.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ0))
      (hu_post.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ0))
  · obtain ⟨c, hc, rfl⟩ := mem_image.1 hkid
    have hcT1 : u ++ [c] ∈ T1 := (mem_filter.1 hc).2
    have hcTch : c ∈ Tch := by
      have hcS0 : pword G d sl γ ++ [c] ∈ S0 := by
        rw [hpw, List.append_assoc]
        exact (mem_shiftS_iff S0 v0 _).1 (mem_filter.1 (mem_filter.1 hcT1).1).1
      obtain ⟨_, z, hz, rfl, _⟩ := hrc.2.2.2 c hcS0
      exact mem_image.2 ⟨z, hz, rfl⟩
    have hcb := hchild_b c hcTch
    have h1le : (1 : ℝ) ≤ max 1 ((d : ℝ) * lamc d) := le_max_left _ _
    exact (max_le hcb.1 hcb.2).trans (le_mul_of_one_le_left hδ0 h1le)

end defectBounds2

/-! ## Section 6: Test list `specTstList` and unified `BatchTreeSpec` rough/shell bounds -/

section specBounds

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `commonPrefixLen` characterization on two paths in a `TreeReg`. -/
lemma commonPrefixLen_ipath {d : ℕ} {lamLo : ℝ} {lam : V → ℝ} {I : Finset V} {r : V}
    (hT : TreeReg G d lamLo lam I r) {sp γ : List V} (hsp : sp ∈ ipath G I r) (hγ : γ ∈ ipath G I r) :
    1 ≤ commonPrefixLen sp γ ∧
    (∀ idx, commonPrefixLen sp γ ≤ idx → (hlt : idx < γ.length) → γ[idx]'hlt ∉ sp) := by
  have h0_sp : sp.head? = some r := ((mem_ipath G).1 hsp).1.1
  have h0_γ : γ.head? = some r := ((mem_ipath G).1 hγ).1.1
  have hge1 : 1 ≤ commonPrefixLen sp γ := by
    cases sp with | nil => simp at h0_sp | cons a xs =>
      cases γ with | nil => simp at h0_γ | cons b ys =>
        have ha : a = r := Option.some.inj h0_sp
        have hb : b = r := Option.some.inj h0_γ
        simp [commonPrefixLen, ha, hb]
  refine ⟨hge1, fun idx hidx hlt hmem => ?_⟩
  obtain ⟨j, hj, hspj⟩ := List.mem_iff_getElem.1 hmem
  have hγ_tk : γ.take (idx + 1) ∈ ipath G I r :=
    prefix_mem_ipath G hγ (List.take_prefix _ _)
      (by intro h; have := congrArg List.length h; simp [Nat.min_eq_left (by omega : idx + 1 ≤ γ.length)] at this)
  have hsp_tk : sp.take (j + 1) ∈ ipath G I r :=
    prefix_mem_ipath G hsp (List.take_prefix _ _)
      (by intro h; have := congrArg List.length h; simp [Nat.min_eq_left (by omega : j + 1 ≤ sp.length)] at this)
  have hlast_eq : (γ.take (idx + 1)).getLastD r = (sp.take (j + 1)).getLastD r := by
    have l1 : (γ.take (idx + 1)).length = idx + 1 := by simp [Nat.min_eq_left (by omega : idx + 1 ≤ γ.length)]
    have l2 : (sp.take (j + 1)).length = j + 1 := by simp [Nat.min_eq_left (by omega : j + 1 ≤ sp.length)]
    rw [getLastD_eq_getElem_of_len r l1, getLastD_eq_getElem_of_len r l2,
      List.getElem_take, List.getElem_take]; exact hspj.symm
  have htk_eq := hT.uniq _ hγ_tk _ hsp_tk hlast_eq
  have hj_eq : j = idx := by
    have := congrArg List.length htk_eq
    simp [Nat.min_eq_left (by omega : idx + 1 ≤ γ.length),
      Nat.min_eq_left (by omega : j + 1 ≤ sp.length)] at this; omega
  -- Show `commonPrefixLen sp γ ≥ idx + 1` whenever `sp.take (idx + 1) = γ.take (idx + 1)`!
  have hcp_ge : ∀ n : ℕ, ∀ l₁ l₂ : List V, n ≤ l₁.length → n ≤ l₂.length →
      l₁.take n = l₂.take n → n ≤ commonPrefixLen l₁ l₂ := by
    intro n
    induction n with
    | zero => intro _ _ _ _ _; exact Nat.zero_le _
    | succ n ih =>
      intro l₁ l₂ h1 h2 heq
      cases l₁ with
      | nil => simp at h1
      | cons a xs =>
        cases l₂ with
        | nil => simp at h2
        | cons b ys =>
          simp only [List.take_succ_cons, List.cons.injEq] at heq
          rcases heq with ⟨rfl, htail⟩
          simp only [commonPrefixLen, ↓reduceIte]
          have := ih xs ys (by simp at h1; omega) (by simp at h2; omega) htail
          omega
  have := hcp_ge (idx + 1) sp γ (by omega) (by omega) (by rw [hj_eq] at htk_eq; exact htk_eq.symm)
  omega

/-- Canonical `RegAnchor` shell depth of a non-spine vertex `y ∈ I` in a `BatchTreeSpec`. -/
noncomputable def anchorDepth {d R : ℕ} {lamLo M : ℝ} {lam : V → ℝ} {O I : Finset V}
    {r : V} {sp : List V} (hspec : BatchTreeSpec G d lamLo lam O R M I r sp) (y : V) : ℕ :=
  if h : y ∈ I ∧ y ∉ sp then Classical.choose (Classical.choose_spec (hspec.reg_of_not_sp y h.1 h.2)) else 0

lemma anchorDepth_spec {d R : ℕ} (hd : 2 ≤ d) {lamLo M : ℝ} {lam : V → ℝ} {O I : Finset V}
    {r : V} {sp : List V} (hspec : BatchTreeSpec G d lamLo lam O R M I r sp)
    {γ : List V} (hγ : γ ∈ ipath G I r) {idx : ℕ} (hidx : idx < γ.length) (hnot : γ[idx] ∉ sp) :
    1 ≤ idx ∧ RegAnchor G d O R I (γ[idx]'hidx) (γ[idx - 1]'(by omega)) (anchorDepth G hspec (γ[idx]'hidx)) ∧
    ∀ w ∈ sp, w ∉ fwdSet G (γ[idx - 1]'(by omega)) (γ[idx]'hidx) (anchorDepth G hspec (γ[idx]'hidx)) := by
  have hyI : γ[idx]'hidx ∈ I := ((mem_ipath G).1 hγ).2 _ (List.getElem_mem hidx)
  have hcond : γ[idx]'hidx ∈ I ∧ γ[idx]'hidx ∉ sp := ⟨hyI, hnot⟩
  set p_y := Classical.choose (hspec.reg_of_not_sp _ hyI hnot)
  have hspec1 : ∃ D_y, RegAnchor G d O R I (γ[idx]'hidx) p_y D_y ∧
      ∀ w ∈ sp, w ∉ fwdSet G p_y (γ[idx]'hidx) D_y :=
    Classical.choose_spec (hspec.reg_of_not_sp _ hyI hnot)
  set D_y := Classical.choose hspec1
  have hspec2 : RegAnchor G d O R I (γ[idx]'hidx) p_y D_y ∧
      ∀ w ∈ sp, w ∉ fwdSet G p_y (γ[idx]'hidx) D_y :=
    Classical.choose_spec hspec1
  have hDeq : anchorDepth G hspec (γ[idx]'hidx) = D_y := by unfold anchorDepth; rw [dif_pos hcond]
  have hr_out : r ∉ fwdSet G p_y (γ[idx]'hidx) D_y :=
    hspec2.2 r (List.mem_of_head? ((mem_ipath G).1 hspec.sp_path).1.1)
  have hγ_tk : γ.take (idx + 1) ∈ ipath G I r :=
    prefix_mem_ipath G hγ (List.take_prefix _ _)
      (by intro h; have := congrArg List.length h; simp [Nat.min_eq_left (by omega : idx + 1 ≤ γ.length)] at this)
  have hγ_tk_last : (γ.take (idx + 1)).getLastD r = γ[idx]'hidx := by
    have hl : (γ.take (idx + 1)).length = idx + 1 := by simp [Nat.min_eq_left (by omega : idx + 1 ≤ γ.length)]
    rw [getLastD_eq_getElem_of_len r hl, List.getElem_take]
  obtain ⟨h2, hprev⟩ := regAnchor_parent_on_path G hspec hspec2.1 hr_out hγ_tk hγ_tk_last
  have hidx1 : 1 ≤ idx := by
    rw [List.length_take, Nat.min_eq_left (by omega : idx + 1 ≤ γ.length)] at h2; omega
  have hp_eq : p_y = γ[idx - 1]'(by omega) := by
    have hdl : (γ.take (idx + 1)).dropLast.length = idx := by
      rw [List.length_dropLast, List.length_take, Nat.min_eq_left (by omega : idx + 1 ≤ γ.length)]; simp
    rw [← hprev, getLastD_eq_getElem_of_len (n := idx - 1) r (by omega),
      List.getElem_dropLast (by omega), List.getElem_take]
  rw [hDeq, ← hp_eq]
  exact ⟨hidx1, hspec2.1, hspec2.2⟩

/-- Explicit test list `specTstList` for `(hspec, γ_in)` (`overlap.md:94`, `C3-overlap.md` §5.4). -/
noncomputable def specTstList {d R : ℕ} (sl : Walks.SlotLabel G d) {lamLo M : ℝ} {lam : V → ℝ}
    {O I : Finset V} {r : V} {sp : List V} (hspec : BatchTreeSpec G d lamLo lam O R M I r sp)
    (γ_in : List V) : List (Tst V d) :=
  let j_sp := commonPrefixLen sp γ_in - 1
  let M_in := γ_in.length - 1
  (List.range γ_in.length).flatMap fun idx =>
    if h : j_sp + 1 ≤ idx ∧ idx < γ_in.length then
      let y := γ_in[idx]'h.2
      let p_y := γ_in[idx - 1]'(by omega)
      let D_y := anchorDepth G hspec y
      (kidsF G p_y y).toList.flatMap fun c_v =>
        (Finset.Ico (max 1 (M_in - idx - 1)) D_y).toList.map fun m =>
          ⟨y, c_v, regCut G d sl y c_v m, m⟩
    else []

lemma mem_specTstList_of {d R : ℕ} (sl : Walks.SlotLabel G d) {lamLo M : ℝ} {lam : V → ℝ}
    {O I : Finset V} {r : V} {sp : List V} (hspec : BatchTreeSpec G d lamLo lam O R M I r sp)
    {γ_in : List V} {idx : ℕ} (hidx1 : commonPrefixLen sp γ_in - 1 + 1 ≤ idx)
    (hidx2 : idx < γ_in.length) {c_v : V}
    (hc : c_v ∈ kidsF G (γ_in[idx - 1]'(by omega)) (γ_in[idx]'hidx2))
    {m : ℕ} (hm1 : max 1 (γ_in.length - 1 - idx - 1) ≤ m)
    (hm2 : m < anchorDepth G hspec (γ_in[idx]'hidx2)) :
    ⟨γ_in[idx]'hidx2, c_v, regCut G d sl (γ_in[idx]'hidx2) c_v m, m⟩ ∈
      specTstList G sl hspec γ_in := by
  unfold specTstList
  rw [List.mem_flatMap]
  refine ⟨idx, List.mem_range.2 hidx2, ?_⟩
  rw [dif_pos ⟨hidx1, hidx2⟩, List.mem_flatMap]
  refine ⟨c_v, Finset.mem_toList.2 hc, List.mem_map.2 ⟨m, ?_, rfl⟩⟩
  exact Finset.mem_toList.2 (Finset.mem_Ico.2 ⟨hm1, hm2⟩)

lemma specTstList_ok_and_count {d R : ℕ} (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1)
    (hP6 : SCCutsPre.P6Stmt d) (hP7 : SCCutsPre.P7Stmt d) (sl : Walks.SlotLabel G d)
    {lamLo M : ℝ} (hlo : 0 < lamLo) {lam : V → ℝ} {O I : Finset V} {r : V} {sp : List V}
    (hlamOK : SCCutsPre.LamOK d lamLo lam) (hcrit : ∀ v, v ∉ O → lam v = lamc d)
    (hspec : BatchTreeSpec G d lamLo lam O R M I r sp) (hR : 1 ≤ R)
    {γ_in : List V} (hγ : γ_in ∈ ipath G I r) :
    let tl := specTstList G sl hspec γ_in
    (∀ t ∈ tl, TstOK G d lam (1 / 6) 1 (2 * Classical.choose hP7) 1 t ∧
      t.sc ≤ 3 * R ∧ ∃ y ∈ γ_in, y = t.hd ∨ G.Adj y t.hd) ∧
    (∀ s : ℕ, (((tl.filter (fun t => t.sc = s)).length : ℕ) : ℝ) ≤ (2 * (d : ℝ)) * (1 + (s : ℝ))) := by
  dsimp only
  obtain ⟨hcp1, hcp_out⟩ := commonPrefixLen_ipath G hspec.tree hspec.sp_path hγ
  constructor
  · intro t ht
    unfold specTstList at ht
    rw [List.mem_flatMap] at ht
    obtain ⟨idx, _, hidx_mem⟩ := ht
    split_ifs at hidx_mem with h
    · rw [List.mem_flatMap] at hidx_mem
      obtain ⟨c_v, hc_mem, hm_mem⟩ := hidx_mem
      rw [List.mem_map] at hm_mem
      obtain ⟨m, hmI, rfl⟩ := hm_mem
      have hm_lo := (Finset.mem_Ico.1 (Finset.mem_toList.1 hmI)).1
      have hm_hi := (Finset.mem_Ico.1 (Finset.mem_toList.1 hmI)).2
      have hnot_sp : γ_in[idx]'h.2 ∉ sp := hcp_out idx (by omega) h.2
      obtain ⟨_, ha_y, _⟩ := anchorDepth_spec G hd hspec hγ h.2 hnot_sp
      have hD2 : 2 ≤ anchorDepth G hspec (γ_in[idx]'h.2) := by omega
      have hc_kf : c_v ∈ kidsF G (γ_in[idx - 1]'(by omega)) (γ_in[idx]'h.2) :=
        Finset.mem_toList.1 hc_mem
      have ha_c := regAnchor_step G ha_y hD2 hc_kf
      have htst := regCut_tstOK G hd hdeg hP6 hP7 sl hlo hlamOK hcrit ha_c hR (m := m) (by omega) (by omega)
      have hsc_le : m ≤ 3 * R := by have := ha_c.2.1; omega
      have hadj : G.Adj (γ_in[idx]'h.2) c_v := (SimpleGraph.mem_neighborFinset G _ _).1 (mem_erase.1 hc_kf).2
      exact ⟨htst, hsc_le, γ_in[idx]'h.2, List.getElem_mem h.2, Or.inr hadj⟩
    · simp at hidx_mem
  · intro s
    -- Count occurrences of `t.sc = s` in `specTstList`!
    set M_in := γ_in.length - 1 with hMindef
    have hcnt_le : ((specTstList G sl hspec γ_in).filter (fun (t : Tst V d) => decide (t.sc = s))).length ≤
        d * (s + 2) := by
      unfold specTstList
      dsimp only
      rw [List.filter_flatMap, List.length_flatMap]
      -- Each `idx` contributes at most `d` if `M_in - (s + 1) ≤ idx ≤ M_in`, and `0` otherwise!
      have hterm : ∀ idx ∈ List.range γ_in.length,
          ((if h : commonPrefixLen sp γ_in - 1 + 1 ≤ idx ∧ idx < γ_in.length then
            (kidsF G (γ_in[idx - 1]'(by omega)) (γ_in[idx]'h.2)).toList.flatMap fun c_v =>
              (Finset.Ico (max 1 (γ_in.length - 1 - idx - 1)) (anchorDepth G hspec (γ_in[idx]'h.2))).toList.map
                fun m => (⟨γ_in[idx]'h.2, c_v, regCut G d sl (γ_in[idx]'h.2) c_v m, m⟩ : Tst V d)
            else []).filter (fun (t : Tst V d) => decide (t.sc = s))).length ≤
            if M_in - (s + 1) ≤ idx then d else 0 := by
        intro idx hidx_r
        split_ifs with h hge
        · rw [List.filter_flatMap, List.length_flatMap]
          have hnot_sp : γ_in[idx]'h.2 ∉ sp := hcp_out idx (by omega) h.2
          obtain ⟨_, ha_y, _⟩ := anchorDepth_spec G hd hspec hγ h.2 hnot_sp
          have hcard_kf : (kidsF G (γ_in[idx - 1]'(by omega)) (γ_in[idx]'h.2)).toList.length = d := by
            rw [Finset.length_toList, regAnchor_kidsF_card G ha_y]
          have h1 : ∀ c_v ∈ (kidsF G (γ_in[idx - 1]'(by omega)) (γ_in[idx]'h.2)).toList,
              (((Finset.Ico (max 1 (γ_in.length - 1 - idx - 1)) (anchorDepth G hspec (γ_in[idx]'h.2))).toList.map
                fun m => (⟨γ_in[idx]'h.2, c_v, regCut G d sl (γ_in[idx]'h.2) c_v m, m⟩ : Tst V d)).filter
                (fun (t : Tst V d) => decide (t.sc = s))).length ≤ 1 := by
            intro c_v _
            rw [List.filter_map, List.length_map]
            have hcomp : ((fun (t : Tst V d) => decide (t.sc = s)) ∘
                fun m => (⟨γ_in[idx]'h.2, c_v, regCut G d sl (γ_in[idx]'h.2) c_v m, m⟩ : Tst V d)) =
                fun m => decide (m = s) := rfl
            rw [hcomp]
            have hnd : (Finset.Ico (max 1 (γ_in.length - 1 - idx - 1))
                (anchorDepth G hspec (γ_in[idx]'h.2))).toList.Nodup := Finset.nodup_toList _
            have hnd_f := hnd.filter (fun m => decide (m = s))
            have hle1 : ∀ a ∈ (Finset.Ico (max 1 (γ_in.length - 1 - idx - 1))
                (anchorDepth G hspec (γ_in[idx]'h.2))).toList.filter (fun m => decide (m = s)), a = s := by
              intro a ha; simpa using (List.mem_filter.1 ha).2
            cases hl : (Finset.Ico (max 1 (γ_in.length - 1 - idx - 1))
                (anchorDepth G hspec (γ_in[idx]'h.2))).toList.filter (fun m => decide (m = s)) with
            | nil => simp
            | cons a t =>
              cases t with
              | nil => simp
              | cons b t' =>
                rw [hl] at hnd_f
                have ha : a = s := hle1 a (by rw [hl]; simp)
                have hb : b = s := hle1 b (by rw [hl]; simp)
                exact absurd (ha.trans hb.symm) (by simp at hnd_f; exact hnd_f.1.1)
          have hsum_le : (((kidsF G (γ_in[idx - 1]'(by omega)) (γ_in[idx]'h.2)).toList.map (fun c_v =>
              (((Finset.Ico (max 1 (γ_in.length - 1 - idx - 1)) (anchorDepth G hspec (γ_in[idx]'h.2))).toList.map
                fun m => (⟨γ_in[idx]'h.2, c_v, regCut G d sl (γ_in[idx]'h.2) c_v m, m⟩ : Tst V d)).filter
                (fun (t : Tst V d) => decide (t.sc = s))).length)).sum) ≤
              (kidsF G (γ_in[idx - 1]'(by omega)) (γ_in[idx]'h.2)).toList.length := by
            have := List.sum_le_card_nsmul _ 1 (fun x hx => by
              obtain ⟨c_v, hc_v, rfl⟩ := List.mem_map.1 hx; exact h1 c_v hc_v)
            simpa using this
          exact hsum_le.trans (le_of_eq hcard_kf)
        · -- `idx < M_in - (s + 1)` ⇒ `s < M_in - idx - 1 ≤ max 1 (M_in - idx - 1)` ⇒ empty filter!
          rw [List.filter_flatMap, List.length_flatMap]
          have hzero : ∀ c_v ∈ (kidsF G (γ_in[idx - 1]'(by omega)) (γ_in[idx]'h.2)).toList,
              (((Finset.Ico (max 1 (γ_in.length - 1 - idx - 1)) (anchorDepth G hspec (γ_in[idx]'h.2))).toList.map
                fun m => (⟨γ_in[idx]'h.2, c_v, regCut G d sl (γ_in[idx]'h.2) c_v m, m⟩ : Tst V d)).filter
                (fun (t : Tst V d) => decide (t.sc = s))).length = 0 := by
            intro c_v _
            rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
            intro t ht
            obtain ⟨m, hm, rfl⟩ := List.mem_map.1 ht
            have := (Finset.mem_Ico.1 (Finset.mem_toList.1 hm)).1
            simp only [decide_eq_true_eq]; omega
          rw [List.sum_eq_zero]
          intro x hx; obtain ⟨c_v, hc_v, rfl⟩ := List.mem_map.1 hx; exact hzero c_v hc_v
        · simp
        · simp
      have hlist_le : ∀ (l : List ℕ) (f g : ℕ → ℕ),
          (∀ x ∈ l, f x ≤ g x) → (l.map f).sum ≤ (l.map g).sum := by
        intro l f g hfg
        induction l with
        | nil => simp
        | cons a t ih =>
          simp only [List.map_cons, List.sum_cons]
          exact Nat.add_le_add (hfg a (by simp)) (ih fun x hx => hfg x (by simp [hx]))
      have hsum_le1 : (((List.range γ_in.length).map fun idx =>
          ((if h : commonPrefixLen sp γ_in - 1 + 1 ≤ idx ∧ idx < γ_in.length then
            (kidsF G (γ_in[idx - 1]'(by omega)) (γ_in[idx]'h.2)).toList.flatMap fun c_v =>
              (Finset.Ico (max 1 (γ_in.length - 1 - idx - 1)) (anchorDepth G hspec (γ_in[idx]'h.2))).toList.map
                fun m => (⟨γ_in[idx]'h.2, c_v, regCut G d sl (γ_in[idx]'h.2) c_v m, m⟩ : Tst V d)
            else []).filter (fun (t : Tst V d) => decide (t.sc = s))).length)).sum ≤
          ((List.range γ_in.length).map (fun idx => if M_in - (s + 1) ≤ idx then d else 0)).sum :=
        hlist_le (List.range γ_in.length) _ _ hterm
      refine Nat.le_trans hsum_le1 ?_
      have hsum_range : ∀ n : ℕ, ((List.range n).map (fun idx => if M_in - (s + 1) ≤ idx then d else 0)).sum =
          ∑ idx ∈ range n, if M_in - (s + 1) ≤ idx then d else 0 := by
        intro n
        induction n with
        | zero => simp
        | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp
      rw [hsum_range γ_in.length, ← Finset.sum_filter, sum_const, smul_eq_mul, mul_comm]
      refine Nat.mul_le_mul_left d ?_
      have hsub : (range γ_in.length).filter (fun idx => M_in - (s + 1) ≤ idx) ⊆
          Ico (M_in - (s + 1)) (M_in + 1) := by
        intro idx hidx; simp only [mem_filter, mem_range, mem_Ico] at hidx ⊢; omega
      exact (card_le_card hsub).trans (by rw [Nat.card_Ico]; omega)
    have hcast : (((specTstList G sl hspec γ_in).filter (fun t => decide (t.sc = s))).length : ℝ) ≤
        (d : ℝ) * ((s : ℝ) + 2) := by exact_mod_cast hcnt_le
    calc (((specTstList G sl hspec γ_in).filter (fun t => decide (t.sc = s))).length : ℝ)
        ≤ (d : ℝ) * ((s : ℝ) + 2) := hcast
      _ ≤ (2 * (d : ℝ)) * (1 + (s : ℝ)) := by nlinarith [Nat.cast_nonneg (α := ℝ) d, Nat.cast_nonneg (α := ℝ) s]

/-- `bfac ε μ tl σ ≥ 1` and `t ∈ tl → tfail μ t σ = 1 → d^{ε * t.sc} ≤ bfac ε μ tl σ`. -/
lemma bfac_ge_one_and_mem {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (μ : (V → Bool) → ℝ)
    (tl : List (Tst V d)) (σ : V → Bool) :
    1 ≤ bfac ε μ tl σ ∧
    ∀ t ∈ tl, tfail μ t σ = 1 → (d : ℝ) ^ (ε * (t.sc : ℝ)) ≤ bfac ε μ tl σ := by
  have hdpos : (0 : ℝ) < d := by positivity
  have hnn : ∀ t : Tst V d, 0 ≤ (d : ℝ) ^ (ε * (t.sc : ℝ)) * tfail μ t σ := fun t => by
    unfold tfail; split_ifs <;> positivity
  have hsum_nn : 0 ≤ (tl.map (fun t => (d : ℝ) ^ (ε * (t.sc : ℝ)) * tfail μ t σ)).sum :=
    List.sum_nonneg fun x hx => by obtain ⟨t, _, rfl⟩ := List.mem_map.1 hx; exact hnn t
  refine ⟨by unfold bfac; linarith, fun t ht htf => ?_⟩
  unfold bfac
  have hmem : (d : ℝ) ^ (ε * (t.sc : ℝ)) * tfail μ t σ ∈
      tl.map (fun t' => (d : ℝ) ^ (ε * (t'.sc : ℝ)) * tfail μ t' σ) := List.mem_map.2 ⟨t, ht, rfl⟩
  have hle : (d : ℝ) ^ (ε * (t.sc : ℝ)) * tfail μ t σ ≤
      (tl.map (fun t' => (d : ℝ) ^ (ε * (t'.sc : ℝ)) * tfail μ t' σ)).sum :=
    List.single_le_sum (fun x hx => by obtain ⟨t', _, rfl⟩ := List.mem_map.1 hx; exact hnn t') _ hmem
  rw [htf, mul_one] at hle
  linarith

/-- Pointwise regular-anchor properties along the middle interval `t' ∈ Ico lo hi`. -/
lemma batchTreeSpec_mid_props {d R : ℕ} (hd : 2 ≤ d)
    (sl : Walks.SlotLabel G d) {lamLo M : ℝ}
    {lam : V → ℝ} {O I : Finset V} {r : V} {sp : List V}
    (hspec : BatchTreeSpec G d lamLo lam O R M I r sp)
    {γ_in : List V} (hγ_in : γ_in ∈ ipath G I r)
    (v0 : Wd d) {z : Wd d} (hp_γin : pword G d sl γ_in = v0 ++ z)
    {l a : ℕ} (ha : a ≤ z.length)
    {s : Wd d} (hza_pref : z.take a <+: s)
    (t' : ℕ)
    (ht' : t' ∈ Ico (max 1 (min a (commonPrefixLen sp γ_in - 1 + 1 - v0.length))) (min a (l - 1))) :
    ∃ (hidx1 : commonPrefixLen sp γ_in - 1 + 1 ≤ v0.length + t') (hidx2 : v0.length + t' < γ_in.length),
      let y := γ_in[v0.length + t']'hidx2
      let p_y := γ_in[v0.length + t' - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hidx2)
      let D_y := anchorDepth G hspec y
      RegAnchor G d O R I y p_y D_y ∧
      r ∉ fwdSet G p_y y D_y ∧
      (γ_in.length - 1) - (v0.length + t') + 1 ≤ D_y ∧
      D_y + (v0.length + t') =
        anchorDepth G hspec (γ_in[commonPrefixLen sp γ_in - 1 + 1]'(Nat.lt_of_le_of_lt hidx1 hidx2)) +
          (commonPrefixLen sp γ_in - 1 + 1) ∧
      γ_in.take (v0.length + t' + 1) ∈ ipath G I r ∧
      (γ_in.take (v0.length + t' + 1)).getLastD r = y ∧
      pword G d sl (γ_in.take (v0.length + t' + 1)) = v0 ++ s.take t' := by
  let j_sp := commonPrefixLen sp γ_in - 1
  let M_in := γ_in.length - 1
  have hMin_eq : v0.length + z.length = M_in := by
    have := congrArg List.length hp_γin
    rw [pword_length G d sl (ne_nil_of_mem_ipath G hγ_in), List.length_append] at this
    exact this.symm
  obtain ⟨hcp1, hcp_out⟩ := commonPrefixLen_ipath G hspec.tree hspec.sp_path hγ_in
  have ht'_lo : max 1 (min a (j_sp + 1 - v0.length)) ≤ t' := (mem_Ico.1 ht').1
  have ht'_hi : t' < min a (l - 1) := (mem_Ico.1 ht').2
  have ht'_lt_a : t' < a := lt_of_lt_of_le ht'_hi (min_le_left a (l - 1))
  have ha1_le_t' : min a (j_sp + 1 - v0.length) ≤ t' := le_trans (le_max_right 1 _) ht'_lo
  have hidx1 : j_sp + 1 ≤ v0.length + t' := by omega
  have hidx2 : v0.length + t' < γ_in.length := by omega
  have hnot_sp : γ_in[v0.length + t']'hidx2 ∉ sp := hcp_out _ (by omega) hidx2
  obtain ⟨_, ha_y, hsp_y⟩ := anchorDepth_spec G hd hspec hγ_in hidx2 hnot_sp
  have hr_out : r ∉ fwdSet G (γ_in[v0.length + t' - 1]'(by omega)) (γ_in[v0.length + t']'hidx2)
      (anchorDepth G hspec (γ_in[v0.length + t']'hidx2)) :=
    hsp_y r (List.mem_of_head? ((mem_ipath G).1 hspec.sp_path).1.1)
  have hdesc_end := regAnchor_desc_step G hspec hγ_in (by omega) hidx2 ha_y
    (M_in - (v0.length + t')) (by omega)
  have hnot_sp0 : γ_in[j_sp + 1]'(by omega) ∉ sp := hcp_out _ (by omega) (by omega)
  obtain ⟨_, ha_0, _⟩ := anchorDepth_spec G hd hspec hγ_in (by omega) hnot_sp0
  have hdesc_0 := regAnchor_desc_step G hspec hγ_in (by omega) (by omega) ha_0
    (v0.length + t' - (j_sp + 1)) (by omega)
  have hD_const : anchorDepth G hspec (γ_in[v0.length + t']'hidx2) + (v0.length + t') =
      anchorDepth G hspec (γ_in[j_sp + 1]'(by omega)) + (j_sp + 1) := by
    have hidx_eq : j_sp + 1 + (v0.length + t' - (j_sp + 1)) = v0.length + t' := by omega
    have ha_0' : RegAnchor G d O R I (γ_in[v0.length + t']'hidx2)
        (γ_in[v0.length + t' - 1]'(by omega))
        (anchorDepth G hspec (γ_in[j_sp + 1]'(by omega)) - (v0.length + t' - (j_sp + 1))) := by
      simpa [hidx_eq] using hdesc_0.2
    have hDeq := regAnchor_D_unique G hd ha_y ha_0'
    have := hdesc_0.1; omega
  have htk_ip : γ_in.take (v0.length + t' + 1) ∈ ipath G I r :=
    prefix_mem_ipath G hγ_in (List.take_prefix _ _)
      (by intro h; have h1 := congrArg List.length h; rw [List.length_take, Nat.min_eq_left (by omega)] at h1; simp at h1)
  have htk_last : (γ_in.take (v0.length + t' + 1)).getLastD r = γ_in[v0.length + t']'hidx2 := by
    have hl : (γ_in.take (v0.length + t' + 1)).length = v0.length + t' + 1 := by
      rw [List.length_take, Nat.min_eq_left (by omega)]
    rw [getLastD_eq_getElem_of_len r hl, List.getElem_take]
  have hs_eq_z : s.take t' = z.take t' := by
    obtain ⟨rem, hrem⟩ := hza_pref
    rw [← hrem, List.take_append_of_le_length (by rw [List.length_take, Nat.min_eq_left ha]; omega),
      List.take_take, min_eq_left (by omega)]
  have htk_pw : pword G d sl (γ_in.take (v0.length + t' + 1)) = v0 ++ s.take t' := by
    rw [← pword_take G d sl γ_in (v0.length + t') hidx2, hp_γin, List.take_append, hs_eq_z]; simp
  exact ⟨hidx1, hidx2, ha_y, hr_out, by omega, hD_const, htk_ip, htk_last, htk_pw⟩

/-- Sum of `thetaB` over any passing prefix `Ico lo cut` (`cut ≤ hi`) of the regular middle interval. -/
lemma batchTreeSpec_tested_pass_sum {d R : ℕ} (hd : 2 ≤ d)
    (sl : Walks.SlotLabel G d) {lamLo M : ℝ} (hlo : 0 < lamLo)
    {lam : V → ℝ} {O I : Finset V} {r : V} {sp : List V}
    (hlam0 : ∀ v, 0 ≤ lam v) (hcrit : ∀ v, v ∉ O → lam v = lamc d)
    (hspec : BatchTreeSpec G d lamLo lam O R M I r sp)
    {γ_in : List V} (hγ_in : γ_in ∈ ipath G I r)
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) (v0 : Wd d)
    {z : Wd d} (hp_γin : pword G d sl γ_in = v0 ++ z)
    {l a : ℕ} (ha : a ≤ z.length)
    {s : Wd d} (hslen : s.length = l) (hza_pref : z.take a <+: s)
    (cut : ℕ) (hcut : cut ≤ min a (l - 1))
    (hpass : ∀ t' ∈ Ico (max 1 (min a (commonPrefixLen sp γ_in - 1 + 1 - v0.length))) cut,
      ∀ hidx2 : v0.length + t' < γ_in.length,
      ∀ z_c ∈ kidsF G (γ_in[v0.length + t' - 1]'(Nat.lt_of_le_of_lt (Nat.sub_le _ 1) hidx2))
        (γ_in[v0.length + t']'hidx2),
      let D_y := anchorDepth G hspec (γ_in[v0.length + t']'hidx2)
      tfail (SCProb.hcMu G lam) ⟨γ_in[v0.length + t']'hidx2, z_c,
        regCut G d sl (γ_in[v0.length + t']'hidx2) z_c (min (l - t') (D_y - 1)), min (l - t') (D_y - 1)⟩ σ = 0 ∧
      tfail (SCProb.hcMu G lam) ⟨γ_in[v0.length + t']'hidx2, z_c,
        regCut G d sl (γ_in[v0.length + t']'hidx2) z_c (min (l - t' - 1) (D_y - 1)), min (l - t' - 1) (D_y - 1)⟩ σ = 0) :
    let S := SCHeat.shiftS (freeS G d sl lam I r σ) v0
    let lamT := SCHeat.shiftL (fun w => lam (wlab G d sl r w)) v0
    let Iocc := ((occW G d sl lam I r σ).filter (fun γ => v0 <+: γ)).image (fun γ => γ.drop v0.length)
    let T1 := SCHeat.trunc1 S l (SCHeat.lev (l + 1) Iocc)
    let lo := max 1 (min a (commonPrefixLen sp γ_in - 1 + 1 - v0.length))
    ∑ t' ∈ Ico lo cut, SCHeat.thetaB d T1 lamT l (SCHeat.lev l Iocc) (s.take t') ≤
      2 * max 1 ((d : ℝ) * lamc d) := by
  dsimp only
  let S := SCHeat.shiftS (freeS G d sl lam I r σ) v0
  let lamT := SCHeat.shiftL (fun w => lam (wlab G d sl r w)) v0
  let Iocc := ((occW G d sl lam I r σ).filter (fun γ => v0 <+: γ)).image (fun γ => γ.drop v0.length)
  let T1 := SCHeat.trunc1 S l (SCHeat.lev (l + 1) Iocc)
  let j_sp := commonPrefixLen sp γ_in - 1
  let lo := max 1 (min a (j_sp + 1 - v0.length))
  let hi := min a (l - 1)
  let K_C : ℝ := max 1 ((d : ℝ) * lamc d)
  change ∑ t' ∈ Ico lo cut, SCHeat.thetaB d T1 lamT l (SCHeat.lev l Iocc) (s.take t') ≤ 2 * K_C
  have hKC0 : 0 ≤ K_C := le_trans zero_le_one (le_max_left _ _)
  have hmid_props := batchTreeSpec_mid_props G hd sl hspec hγ_in v0 hp_γin (l := l) ha hza_pref
  have hMin_eq : v0.length + z.length = γ_in.length - 1 := by
    have := congrArg List.length hp_γin
    rw [pword_length G d sl (ne_nil_of_mem_ipath G hγ_in), List.length_append] at this
    exact this.symm
  by_cases hem : (Ico lo cut).Nonempty
  · obtain ⟨t0, ht0⟩ := hem
    have ht0_hi : t0 ∈ Ico lo hi := mem_Ico.2 ⟨(mem_Ico.1 ht0).1, lt_of_lt_of_le (mem_Ico.1 ht0).2 hcut⟩
    obtain ⟨hidx1_0, hidx2_0, _, _, _, _, _, _, _⟩ := hmid_props t0 ht0_hi
    set D0 : ℕ := anchorDepth G hspec (γ_in[commonPrefixLen sp γ_in - 1 + 1]'(Nat.lt_of_le_of_lt hidx1_0 hidx2_0)) +
      (commonPrefixLen sp γ_in - 1 + 1) with hD0def
    set C_const : ℕ := min (l - 1) (D0 - 1 - v0.length) with hCcdef
    have hpt_pass : ∀ t' ∈ Ico lo cut,
        SCHeat.thetaB d T1 lamT l (SCHeat.lev l Iocc) (s.take t') ≤
          K_C * (((1 : ℝ) + ((C_const - t' : ℕ) : ℝ)) ^ 2)⁻¹ := by
      intro t' ht'
      have ht'_hi : t' ∈ Ico lo hi := mem_Ico.2 ⟨(mem_Ico.1 ht').1, lt_of_lt_of_le (mem_Ico.1 ht').2 hcut⟩
      obtain ⟨hidx1, hidx2, ha_y, hr_out, hDy_lb, hD_const, htk_ip, htk_last, htk_pw⟩ := hmid_props t' ht'_hi
      change anchorDepth G hspec (γ_in[v0.length + t']'hidx2) + (v0.length + t') = D0 at hD_const
      have ht'_lt_hi : t' < hi := (mem_Ico.1 ht'_hi).2
      have ht'_lt_l1 : t' < l - 1 := lt_of_lt_of_le ht'_lt_hi (min_le_right a (l - 1))
      have ht'_lt_a : t' < a := lt_of_lt_of_le ht'_lt_hi (min_le_left a (l - 1))
      have ht'len : (s.take t').length = t' := by
        rw [List.length_take, hslen, Nat.min_eq_left (by omega)]
      have hD2 : 2 ≤ anchorDepth G hspec (γ_in[v0.length + t']'hidx2) := by omega
      have hps := thetaB_pass_step G hd sl hlam0 hcrit hlo hspec hσ v0 (l := l)
        (u := s.take t') (by rw [ht'len]; omega)
        htk_ip htk_pw (by rw [htk_last]; exact ha_y) hD2 (by rw [htk_last]; exact hr_out)
        (by rw [htk_last, ht'len]; exact hpass t' ht' hidx2)
      rw [ht'len] at hps
      have hm2_eq : min (l - t' - 1) (anchorDepth G hspec (γ_in[v0.length + t']'hidx2) - 1) = C_const - t' := by
        rw [hCcdef]; omega
      rwa [hm2_eq] at hps
    have hinj : Set.InjOn (fun t' => C_const - t') (Ico lo cut : Set ℕ) := by
      intro t₁ h1 t₂ h2 heq; dsimp only at heq
      have ht1_hi : t₁ ∈ Ico lo hi := mem_Ico.2 ⟨(mem_Ico.1 h1).1, lt_of_lt_of_le (mem_Ico.1 h1).2 hcut⟩
      have ht2_hi : t₂ ∈ Ico lo hi := mem_Ico.2 ⟨(mem_Ico.1 h2).1, lt_of_lt_of_le (mem_Ico.1 h2).2 hcut⟩
      obtain ⟨_, h1_idx2, _, _, h1lb, h1c, _, _, _⟩ := hmid_props t₁ ht1_hi
      obtain ⟨_, h2_idx2, _, _, h2lb, h2c, _, _, _⟩ := hmid_props t₂ ht2_hi
      change anchorDepth G hspec (γ_in[v0.length + t₁]'h1_idx2) + (v0.length + t₁) = D0 at h1c
      change anchorDepth G hspec (γ_in[v0.length + t₂]'h2_idx2) + (v0.length + t₂) = D0 at h2c
      have h1lt_l1 : t₁ < l - 1 := lt_of_lt_of_le (mem_Ico.1 ht1_hi).2 (min_le_right a (l - 1))
      have h1lt_a : t₁ < a := lt_of_lt_of_le (mem_Ico.1 ht1_hi).2 (min_le_left a (l - 1))
      have h2lt_l1 : t₂ < l - 1 := lt_of_lt_of_le (mem_Ico.1 ht2_hi).2 (min_le_right a (l - 1))
      have h2lt_a : t₂ < a := lt_of_lt_of_le (mem_Ico.1 ht2_hi).2 (min_le_left a (l - 1))
      have hlt1 : t₁ < C_const := by rw [hCcdef]; omega
      have hlt2 : t₂ < C_const := by rw [hCcdef]; omega
      omega
    have hsub_rg : (Ico lo cut).image (fun t' => C_const - t') ⊆ range (C_const + 1) := by
      intro m hm; obtain ⟨t', _, rfl⟩ := mem_image.1 hm; exact mem_range.2 (by omega)
    have hsum2 : ∑ m ∈ (Ico lo cut).image (fun t' => C_const - t'), (((1 : ℝ) + (m : ℝ)) ^ 2)⁻¹ ≤ 2 := by
      calc ∑ m ∈ (Ico lo cut).image (fun t' => C_const - t'), (((1 : ℝ) + (m : ℝ)) ^ 2)⁻¹
          ≤ ∑ m ∈ range (C_const + 1), (((1 : ℝ) + (m : ℝ)) ^ 2)⁻¹ :=
            sum_le_sum_of_subset_of_nonneg hsub_rg (fun _ _ _ => by positivity)
        _ = ∑ m ∈ range (C_const + 1), (((m : ℝ) + 1) ^ 2)⁻¹ :=
            sum_congr rfl fun _ _ => by ring
        _ ≤ 2 - 2 / (((C_const + 1 : ℕ) : ℝ) + 1) := SCArms.sum_inv_sq_le (C_const + 1)
        _ ≤ 2 := by
            have : (0 : ℝ) ≤ 2 / (((C_const + 1 : ℕ) : ℝ) + 1) := by positivity
            linarith only [this]
    calc ∑ t' ∈ Ico lo cut, SCHeat.thetaB d T1 lamT l (SCHeat.lev l Iocc) (s.take t')
        ≤ ∑ t' ∈ Ico lo cut, K_C * (((1 : ℝ) + ((C_const - t' : ℕ) : ℝ)) ^ 2)⁻¹ := sum_le_sum hpt_pass
      _ = K_C * ∑ t' ∈ Ico lo cut, (((1 : ℝ) + ((C_const - t' : ℕ) : ℝ)) ^ 2)⁻¹ := (mul_sum _ _ _).symm
      _ = K_C * ∑ m ∈ (Ico lo cut).image (fun t' => C_const - t'), (((1 : ℝ) + (m : ℝ)) ^ 2)⁻¹ := by
          rw [Finset.sum_image (f := fun m : ℕ => (((1 : ℝ) + (m : ℝ)) ^ 2)⁻¹) hinj]
      _ ≤ K_C * 2 := mul_le_mul_of_nonneg_left hsum2 hKC0
      _ = 2 * K_C := by ring
  · rw [Finset.not_nonempty_iff_eq_empty.1 hem, sum_empty]
    exact mul_nonneg (by norm_num) hKC0

set_option maxHeartbeats 450000 in
/-- Tested regular middle interval bound (`hpiece2` of `batchTreeSpec_rough_and_shell`), split out
so both lemmas stay small and fast to check. -/
lemma batchTreeSpec_tested_mid {d R : ℕ} (hd : 2 ≤ d) (hR4 : 4 ≤ R)
    (sl : Walks.SlotLabel G d) {lamLo M : ℝ} (hlo : 0 < lamLo)
    {lam : V → ℝ} {O I : Finset V} {r : V} {sp : List V}
    (hlam0 : ∀ v, 0 ≤ lam v) (hcrit : ∀ v, v ∉ O → lam v = lamc d)
    (hspec : BatchTreeSpec G d lamLo lam O R M I r sp)
    {γ_in : List V} (hγ_in : γ_in ∈ ipath G I r)
    (tl : List (Tst V d))
    (htl : ∀ idx (hidx1 : commonPrefixLen sp γ_in - 1 + 1 ≤ idx) (hidx2 : idx < γ_in.length),
      ∀ c_v ∈ kidsF G (γ_in[idx - 1]'(by omega)) (γ_in[idx]'hidx2),
      ∀ m, max 1 (γ_in.length - 1 - idx - 1) ≤ m → m < anchorDepth G hspec (γ_in[idx]'hidx2) →
        ⟨γ_in[idx]'hidx2, c_v, regCut G d sl (γ_in[idx]'hidx2) c_v m, m⟩ ∈ tl)
    {σ : V → Bool} (hσ : 0 < SCProb.hcMu G lam σ) (v0 : Wd d)
    {z : Wd d} (hp_γin : pword G d sl γ_in = v0 ++ z)
    {l a : ℕ} (hzl : z.length ≤ l) (ha : a ≤ z.length)
    {s : Wd d}
    (hs_lev : s ∈ SCHeat.level (SCHeat.trunc1 (SCHeat.shiftS (freeS G d sl lam I r σ) v0) l
      (SCHeat.lev (l + 1) (((occW G d sl lam I r σ).filter (fun γ => v0 <+: γ)).image
        (fun γ => γ.drop v0.length)))) l)
    (hza_pref : z.take a <+: s)
    {K_h2 C_suf ε : ℝ} (hKh2 : 0 ≤ K_h2) (hCsuf0 : 0 ≤ C_suf) (hε : 0 < ε)
    (hIco_s : ∀ p q : ℕ, p ≤ q → q ≤ l →
      ∑ t' ∈ Ico p q, SCHeat.thetaInf d
        (SCHeat.trunc1 (SCHeat.shiftS (freeS G d sl lam I r σ) v0) l
          (SCHeat.lev (l + 1) (((occW G d sl lam I r σ).filter (fun γ => v0 <+: γ)).image
            (fun γ => γ.drop v0.length))))
        (SCHeat.shiftL (fun w => lam (wlab G d sl r w)) v0) l (s.take t') ≤
      C_suf * (Real.sqrt (((q - p : ℕ) : ℝ)) + ((q - p : ℕ) : ℝ) / Real.sqrt (R : ℝ) + 1)) :
    let S := SCHeat.shiftS (freeS G d sl lam I r σ) v0
    let lamT := SCHeat.shiftL (fun w => lam (wlab G d sl r w)) v0
    let Iocc := ((occW G d sl lam I r σ).filter (fun γ => v0 <+: γ)).image (fun γ => γ.drop v0.length)
    let T1 := SCHeat.trunc1 S l (SCHeat.lev (l + 1) Iocc)
    let j_sp := commonPrefixLen sp γ_in - 1
    let lo := max 1 (min a (j_sp + 1 - v0.length))
    let hi := min a (l - 1)
    let A := K_h2 * C_suf
    let α_e := ε * Real.log (d : ℝ) / 2
    let K_C := max 1 ((d : ℝ) * lamc d)
    Real.exp (K_h2 * ∑ t' ∈ Ico lo hi, SCHeat.thetaB d T1 lamT l (SCHeat.lev l Iocc) (s.take t')) ≤
      Real.exp (K_h2 * (2 * K_C) + (A ^ 2 / (4 * α_e) + A ^ 2 * 3 / α_e + A + ε * Real.log (d : ℝ))) *
        bfac ε (SCProb.hcMu G lam) tl σ := by
  dsimp only
  let S := SCHeat.shiftS (freeS G d sl lam I r σ) v0
  let lamT := SCHeat.shiftL (fun w => lam (wlab G d sl r w)) v0
  let Iocc := ((occW G d sl lam I r σ).filter (fun γ => v0 <+: γ)).image (fun γ => γ.drop v0.length)
  let T1 := SCHeat.trunc1 S l (SCHeat.lev (l + 1) Iocc)
  let β_full := SCHeat.lev l Iocc
  let j_sp := commonPrefixLen sp γ_in - 1
  let M_in := γ_in.length - 1
  let lo := max 1 (min a (j_sp + 1 - v0.length))
  let hi := min a (l - 1)
  let A : ℝ := K_h2 * C_suf
  let α_e : ℝ := ε * Real.log (d : ℝ) / 2
  let K_C : ℝ := max 1 ((d : ℝ) * lamc d)
  let E_pass : ℝ := K_h2 * (2 * K_C)
  let E_fail : ℝ := A ^ 2 / (4 * α_e) + A ^ 2 * 3 / α_e + A + ε * Real.log (d : ℝ)
  change Real.exp (K_h2 * ∑ t' ∈ Ico lo hi, SCHeat.thetaB d T1 lamT l β_full (s.take t')) ≤
    Real.exp (E_pass + E_fail) * bfac ε (SCProb.hcMu G lam) tl σ
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hdpos : (0 : ℝ) < d := by linarith only [hd1]
  have hlogd : 0 < Real.log (d : ℝ) := Real.log_pos hd1
  have hαe : 0 < α_e := by dsimp only [α_e]; positivity
  have hA0' : 0 ≤ A := mul_nonneg hKh2 hCsuf0
  have hR1_le : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (show 1 ≤ R by omega)
  have hexp_d : ∀ x : ℝ, Real.exp (x * Real.log (d : ℝ)) = (d : ℝ) ^ x := fun x => by
    rw [Real.rpow_def_of_pos hdpos, mul_comm]
  have hslen : s.length = l := (mem_filter.1 hs_lev).2
  have hMin_eq : v0.length + z.length = M_in := by
    have := congrArg List.length hp_γin
    rw [pword_length G d sl (ne_nil_of_mem_ipath G hγ_in), List.length_append] at this
    exact this.symm
  have hβf_sub : β_full ⊆ SCHeat.level T1 l :=
    lev_Iocc_sub_level_trunc1 G sl hlam0 hspec.tree hσ v0 l
  have hbf := bfac_ge_one_and_mem hd ε (SCProb.hcMu G lam) tl σ
  have hmid_props := batchTreeSpec_mid_props G hd sl hspec hγ_in v0 hp_γin (l := l) ha hza_pref
  let badAt : ℕ → Prop := fun t' => ∃ ht' : t' ∈ Ico lo hi,
    let idx := v0.length + t'
    ∃ hidx2 : idx < γ_in.length,
    ∃ z_c ∈ kidsF G (γ_in[idx - 1]'(by omega)) (γ_in[idx]'hidx2),
    let D_y := anchorDepth G hspec (γ_in[idx]'hidx2)
    tfail (SCProb.hcMu G lam) ⟨γ_in[idx]'hidx2, z_c,
      regCut G d sl (γ_in[idx]'hidx2) z_c (min (l - t') (D_y - 1)), min (l - t') (D_y - 1)⟩ σ = 1 ∨
    tfail (SCProb.hcMu G lam) ⟨γ_in[idx]'hidx2, z_c,
      regCut G d sl (γ_in[idx]'hidx2) z_c (min (l - t' - 1) (D_y - 1)), min (l - t' - 1) (D_y - 1)⟩ σ = 1
  have hpass_sum : ∀ cut : ℕ, cut ≤ hi → (∀ t' ∈ Ico lo cut, ¬ badAt t') →
      ∑ t' ∈ Ico lo cut, SCHeat.thetaB d T1 lamT l β_full (s.take t') ≤ 2 * K_C := by
    intro cut hcut hnobad
    refine batchTreeSpec_tested_pass_sum G hd sl hlo hlam0 hcrit hspec hγ_in hσ v0 hp_γin ha hslen hza_pref cut hcut ?_
    intro t' ht' hidx2 z_c hz_c
    have ht'_hi : t' ∈ Ico lo hi := mem_Ico.2 ⟨(mem_Ico.1 ht').1, lt_of_lt_of_le (mem_Ico.1 ht').2 hcut⟩
    have hnb := hnobad t' ht'
    constructor <;> (unfold tfail; split_ifs with hlt <;> [exfalso; rfl])
    · exact hnb ⟨ht'_hi, hidx2, z_c, hz_c, Or.inl (by unfold tfail; rw [if_pos hlt])⟩
    · exact hnb ⟨ht'_hi, hidx2, z_c, hz_c, Or.inr (by unfold tfail; rw [if_pos hlt])⟩
  by_cases hex : ∃ t', badAt t'
  · obtain ⟨t_star, hts_bad, hts_min⟩ : ∃ t_star, badAt t_star ∧ ∀ t', badAt t' → t_star ≤ t' :=
      ⟨Nat.find hex, Nat.find_spec hex, fun _ h => Nat.find_min' hex h⟩
    obtain ⟨hts_mem, hidx2_s, z_c, hz_c, hfail_or⟩ := hts_bad
    have hts_ge : lo ≤ t_star := (mem_Ico.1 hts_mem).1
    have hts_lt : t_star < hi := (mem_Ico.1 hts_mem).2
    have hbef : ∑ t' ∈ Ico lo t_star, SCHeat.thetaB d T1 lamT l β_full (s.take t') ≤ 2 * K_C :=
      hpass_sum t_star (le_of_lt hts_lt) (fun t' ht' hb =>
        not_le.2 (mem_Ico.1 ht').2 (hts_min t' hb))
    obtain ⟨hidx1_s, h_u1, ha_s, h_u2, hDs_lb, h_u3, h_u4, h_u5, h_u6⟩ := hmid_props t_star hts_mem
    have hfail_ex : ∃ s_star : ℕ, hi - t_star ≤ s_star + 1 ∧ s_star + 1 ≤ 3 * R ∧
        (d : ℝ) ^ (ε * (s_star : ℝ)) ≤ bfac ε (SCProb.hcMu G lam) tl σ := by
      clear h_u6 h_u5 h_u4 h_u3 h_u2
      clear hpass_sum hbef hIco_s hs_lev hβf_sub hmid_props hαe hA0' hR1_le hexp_d hlogd hdpos hd1
      clear hts_min hex badAt E_fail E_pass K_C α_e A β_full T1 Iocc lamT S hts_mem hts_ge
      clear hslen hza_pref hp_γin hγ_in hKh2 hCsuf0 hlo hlam0 hcrit hσ hR4
      dsimp only at hfail_or
      generalize hDsdef : anchorDepth G hspec (γ_in[v0.length + t_star]'hidx2_s) = D_s at hfail_or ha_s hDs_lb
      have hDs_le : D_s ≤ 3 * R := ha_s.2.1
      have hnat : 2 ≤ D_s ∧
          max 1 (γ_in.length - 1 - (v0.length + t_star) - 1) ≤ min (l - t_star) (D_s - 1) ∧
          min (l - t_star) (D_s - 1) < D_s ∧
          hi - t_star ≤ min (l - t_star) (D_s - 1) + 1 ∧
          min (l - t_star) (D_s - 1) + 1 ≤ 3 * R ∧
          max 1 (γ_in.length - 1 - (v0.length + t_star) - 1) ≤ min (l - t_star - 1) (D_s - 1) ∧
          min (l - t_star - 1) (D_s - 1) < D_s ∧
          hi - t_star ≤ min (l - t_star - 1) (D_s - 1) + 1 ∧
          min (l - t_star - 1) (D_s - 1) + 1 ≤ 3 * R := by
        clear htl hbf hfail_or ha_s hz_c hDsdef hidx1_s hidx2_s h_u1
        have h1 : hi ≤ a := min_le_left a (l - 1)
        have h2 : hi ≤ l - 1 := min_le_right a (l - 1)
        omega
      obtain ⟨_, hs1_lo, hs1_hi, hs1_len, hs1_3R, hs2_lo, hs2_hi, hs2_len, hs2_3R⟩ := hnat
      rcases hfail_or with hf1 | hf2
      · generalize hs1def : min (l - t_star) (D_s - 1) = s1 at hf1
        have hmem := htl (v0.length + t_star) hidx1_s hidx2_s z_c hz_c s1
          (hs1def ▸ hs1_lo) (hDsdef.symm ▸ (hs1def ▸ hs1_hi))
        have hpay := hbf.2 _ hmem hf1
        exact ⟨s1, hs1def ▸ hs1_len, hs1def ▸ hs1_3R, hpay⟩
      · generalize hs2def : min (l - t_star - 1) (D_s - 1) = s2 at hf2
        have hmem := htl (v0.length + t_star) hidx1_s hidx2_s z_c hz_c s2
          (hs2def ▸ hs2_lo) (hDsdef.symm ▸ (hs2def ▸ hs2_hi))
        have hpay := hbf.2 _ hmem hf2
        exact ⟨s2, hs2def ▸ hs2_len, hs2def ▸ hs2_3R, hpay⟩
    obtain ⟨s_star, hlen_s, hs_3R, hbf_s⟩ := hfail_ex
    have haft : K_h2 * ∑ t' ∈ Ico t_star hi, SCHeat.thetaB d T1 lamT l β_full (s.take t') ≤
        E_fail + ε * Real.log (d : ℝ) * (s_star : ℝ) := by
      have htb_ti : ∑ t' ∈ Ico t_star hi, SCHeat.thetaB d T1 lamT l β_full (s.take t') ≤
          ∑ t' ∈ Ico t_star hi, SCHeat.thetaInf d T1 lamT l (s.take t') :=
        sum_le_sum fun t' _ => SCHeat.thetaB_le_thetaInf d T1 lamT l hβf_sub _
      have hhi_le_l : hi ≤ l := (min_le_right a (l - 1)).trans (Nat.sub_le l 1)
      have h1 := htb_ti.trans (hIco_s t_star hi (le_of_lt hts_lt) hhi_le_l)
      have hle_s : ((hi - t_star : ℕ) : ℝ) ≤ ((s_star + 1 : ℕ) : ℝ) := by exact_mod_cast hlen_s
      have hs3R : ((s_star + 1 : ℕ) : ℝ) ≤ 3 * (R : ℝ) := by exact_mod_cast hs_3R
      have h2 := sqrt_le_lin_add_const hαe hA0' (Nat.cast_nonneg (s_star + 1))
      have h3 := r_dichotomy (M := 3) (by norm_num) hαe hA0' (Nat.cast_nonneg (s_star + 1)) hR1_le hs3R
      have h4 : K_h2 * ∑ t' ∈ Ico t_star hi, SCHeat.thetaB d T1 lamT l β_full (s.take t') ≤
          A * Real.sqrt (((s_star + 1 : ℕ) : ℝ)) + A * (((s_star + 1 : ℕ) : ℝ) / Real.sqrt (R : ℝ)) + A := by
        have hmul := mul_le_mul_of_nonneg_left h1 hKh2
        rw [← mul_assoc] at hmul
        change K_h2 * ∑ t' ∈ Ico t_star hi, SCHeat.thetaB d T1 lamT l β_full (s.take t') ≤
            A * (Real.sqrt (((hi - t_star : ℕ) : ℝ)) + ((hi - t_star : ℕ) : ℝ) / Real.sqrt (R : ℝ) + 1) at hmul
        have hsq_le : Real.sqrt (((hi - t_star : ℕ) : ℝ)) ≤ Real.sqrt (((s_star + 1 : ℕ) : ℝ)) :=
          Real.sqrt_le_sqrt hle_s
        have hdiv_le : ((hi - t_star : ℕ) : ℝ) / Real.sqrt (R : ℝ) ≤ ((s_star + 1 : ℕ) : ℝ) / Real.sqrt (R : ℝ) := by gcongr
        refine hmul.trans ?_
        rw [mul_add, mul_add, mul_one]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hsq_le hA0')
          (mul_le_mul_of_nonneg_left hdiv_le hA0')) le_rfl
      have hcast : ((s_star + 1 : ℕ) : ℝ) = (s_star : ℝ) + 1 := by push_cast; ring
      rw [hcast] at h2 h3 h4
      have hlin : 2 * α_e * ((s_star : ℝ) + 1) = ε * Real.log (d : ℝ) + ε * Real.log (d : ℝ) * (s_star : ℝ) := by
        dsimp only [α_e]; ring
      dsimp only [E_fail]; linarith only [h4, h2, h3, hlin]
    have hsplit : ∑ t' ∈ Ico lo hi, SCHeat.thetaB d T1 lamT l β_full (s.take t') =
        (∑ t' ∈ Ico lo t_star, SCHeat.thetaB d T1 lamT l β_full (s.take t')) +
        ∑ t' ∈ Ico t_star hi, SCHeat.thetaB d T1 lamT l β_full (s.take t') :=
      (Finset.sum_Ico_consecutive _ hts_ge (le_of_lt hts_lt)).symm
    rw [hsplit, mul_add]
    have htot : K_h2 * ∑ t' ∈ Ico lo t_star, SCHeat.thetaB d T1 lamT l β_full (s.take t') +
        K_h2 * ∑ t' ∈ Ico t_star hi, SCHeat.thetaB d T1 lamT l β_full (s.take t') ≤
        (E_pass + E_fail) + (ε * (s_star : ℝ)) * Real.log (d : ℝ) := by
      have hpb : K_h2 * ∑ t' ∈ Ico lo t_star, SCHeat.thetaB d T1 lamT l β_full (s.take t') ≤ E_pass :=
        mul_le_mul_of_nonneg_left hbef hKh2
      have hcomm : (ε * (s_star : ℝ)) * Real.log (d : ℝ) = ε * Real.log (d : ℝ) * (s_star : ℝ) := by ring
      linarith only [hpb, haft, hcomm]
    calc Real.exp (K_h2 * ∑ t' ∈ Ico lo t_star, SCHeat.thetaB d T1 lamT l β_full (s.take t') +
            K_h2 * ∑ t' ∈ Ico t_star hi, SCHeat.thetaB d T1 lamT l β_full (s.take t'))
        ≤ Real.exp ((E_pass + E_fail) + (ε * (s_star : ℝ)) * Real.log (d : ℝ)) := Real.exp_le_exp.2 htot
      _ = Real.exp (E_pass + E_fail) * (d : ℝ) ^ (ε * (s_star : ℝ)) := by rw [Real.exp_add, hexp_d]
      _ ≤ Real.exp (E_pass + E_fail) * bfac ε (SCProb.hcMu G lam) tl σ :=
          mul_le_mul_of_nonneg_left hbf_s (Real.exp_pos _).le
  · push Not at hex
    have hall_p := hpass_sum hi le_rfl (fun t' _ => hex t')
    have hEf0 : 0 ≤ E_fail := by dsimp only [E_fail]; positivity
    have hpb : K_h2 * ∑ t' ∈ Ico lo hi, SCHeat.thetaB d T1 lamT l β_full (s.take t') ≤ E_pass :=
      mul_le_mul_of_nonneg_left hall_p hKh2
    have hexp_p : Real.exp (K_h2 * ∑ t' ∈ Ico lo hi, SCHeat.thetaB d T1 lamT l β_full (s.take t')) ≤
        Real.exp (E_pass + E_fail) := Real.exp_le_exp.2 (le_trans hpb (le_add_of_nonneg_right hEf0))
    calc Real.exp (K_h2 * ∑ t' ∈ Ico lo hi, SCHeat.thetaB d T1 lamT l β_full (s.take t'))
        ≤ Real.exp (E_pass + E_fail) * 1 := by rw [mul_one]; exact hexp_p
      _ ≤ Real.exp (E_pass + E_fail) * bfac ε (SCProb.hcMu G lam) tl σ :=
          mul_le_mul_of_nonneg_left hbf.1 (Real.exp_pos _).le

end specBounds

section specBoundsGlobal

/-- Unified `(D5)` rough and shell bounds on ANY `BatchTreeSpec`, for ANY test list `tl` containing
all required regular forward tests along `γ_in` (`overlap.md:88–97`, `C3-overlap.md` §4 (D5)). -/
lemma batchTreeSpec_rough_and_shell {d : ℕ} (hd : 2 ≤ d)
    {M : ℝ} (hM0 : 0 ≤ M) (h₀ : ℕ) {C_h2 K_h2 : ℝ} (hCh2 : 0 ≤ C_h2) (hKh2 : 0 ≤ K_h2) :
    ∃ R1 : ℕ, 4 ≤ R1 ∧ ∀ ζ ε : ℝ, 0 < ζ → 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ d + 1) →
      ∀ {R : ℕ}, R1 ≤ R → ∀ (sl : Walks.SlotLabel G d) {lamLo : ℝ} (hlo : 0 < lamLo)
        {lam : V → ℝ} {O I : Finset V} {r : V} {sp : List V},
        (∀ v, 0 ≤ lam v) → (∀ v, v ∉ O → lam v = lamc d) →
        ∀ (hspec : BatchTreeSpec G d lamLo lam O R M I r sp),
        ∀ {γ_in : List V}, γ_in ∈ ipath G I r →
        ∀ (tl : List (Tst V d)),
          (∀ idx (hidx1 : commonPrefixLen sp γ_in - 1 + 1 ≤ idx) (hidx2 : idx < γ_in.length),
            ∀ c_v ∈ kidsF G (γ_in[idx - 1]'(by omega)) (γ_in[idx]'hidx2),
            ∀ m, max 1 (γ_in.length - 1 - idx - 1) ≤ m → m < anchorDepth G hspec (γ_in[idx]'hidx2) →
              ⟨γ_in[idx]'hidx2, c_v, regCut G d sl (γ_in[idx]'hidx2) c_v m, m⟩ ∈ tl) →
        ∀ (σ : V → Bool), 0 < SCProb.hcMu G lam σ → ∀ (v0 : Wd d), v0.length ≤ 1 →
          let S := SCHeat.shiftS (freeS G d sl lam I r σ) v0
          let lamT := SCHeat.shiftL (fun w => lam (wlab G d sl r w)) v0
          let Iocc := ((occW G d sl lam I r σ).filter (fun γ => v0 <+: γ)).image (fun γ => γ.drop v0.length)
          let j_sp := commonPrefixLen sp γ_in - 1
          ∀ z ∈ S, wlab G d sl r (v0 ++ z) = γ_in.getLastD r →
            ∀ l : ℕ, z.length ≤ l → ∀ a : ℕ, a ≤ z.length →
              ∀ s ∈ (SCHeat.level (SCHeat.trunc1 S l (SCHeat.lev (l + 1) Iocc)) l).filter
                  (fun s => z.take a <+: s),
                h2RoughBound d C_h2 K_h2 (SCHeat.trunc1 S l (SCHeat.lev (l + 1) Iocc)) lamT l s ≤
                  C * (d : ℝ) ^ (-(1 - ζ) * (l : ℝ)) ∧
                h2ShellBound d h₀ C_h2 K_h2 (SCHeat.trunc1 S l (SCHeat.lev (l + 1) Iocc)) lamT l
                    (if l = z.length then (SCHeat.lev l Iocc).erase z else SCHeat.lev l Iocc) s ≤
                  C * (d : ℝ) ^ (-(l : ℝ) + ε * ((j_sp + (l - a) : ℕ) : ℝ)) *
                    bfac ε (SCProb.hcMu G lam) tl σ := by
  obtain ⟨C_suf, hCsuf0, hIco⟩ := sum_thetaInf_Ico hd
  obtain ⟨R1, hR1_4, C_T, hCT0, hTsum⟩ := epsH_suffix_sum hd h₀ hCh2 hKh2 hCsuf0
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (show 1 < d by omega)
  have hdpos : (0 : ℝ) < d := by linarith
  have hlogd : 0 < Real.log (d : ℝ) := Real.log_pos hd1
  have hρpos := rhoC_pos hd
  have hρlt1 := rhoC_lt_one hd
  have hA0 := cs_A0_pos hd
  refine ⟨R1, hR1_4, fun ζ ε hζ hε => ?_⟩
  set A : ℝ := K_h2 * C_suf with hAdef
  have hA0' : 0 ≤ A := mul_nonneg hKh2 hCsuf0
  -- Constants for `h2RoughBound`:
  set α_z : ℝ := ζ * Real.log (d : ℝ) / 2 with hαzdef
  have hαz : 0 < α_z := by positivity
  set C_rough : ℝ := C_h2 * Real.exp (A ^ 2 / (4 * α_z) + A ^ 2 * M / α_z + A) with hCrdef
  -- Constants for `h2ShellBound`:
  set α_e : ℝ := ε * Real.log (d : ℝ) / 2 with hαedef
  have hαe : 0 < α_e := by positivity
  set K_C : ℝ := max 1 ((d : ℝ) * lamc d) with hKCdef
  set E_erase : ℝ := K_h2 * (2 + 2 * am_A0 d / (1 - rhoC d)) with hEerdef
  set E_sp : ℝ := A ^ 2 / (4 * α_e) + A ^ 2 * M / α_e + 3 * A with hEspdef
  set E_suf : ℝ := A ^ 2 / (4 * α_e) + A ^ 2 * M / α_e + A with hEsufdef
  set E_pass : ℝ := K_h2 * (2 * K_C) with hEpassdef
  set E_fail : ℝ := A ^ 2 / (4 * α_e) + A ^ 2 * 3 / α_e + A + ε * Real.log (d : ℝ) with hEfaildef
  set C_shell : ℝ := C_h2 * C_T * Real.exp (E_erase + E_sp + E_suf + E_pass + E_fail) with hCshdef
  refine ⟨max C_rough C_shell, by positivity, fun V _ _ G _ hdeg {R} hR sl {lamLo} hlo {lam O I r sp}
      hlam0 hcrit hspec {γ_in} hγ_in tl htl σ hσ v0 hv0 => ?_⟩
  dsimp only
  set S0 := freeS G d sl lam I r σ with hS0def
  set S := SCHeat.shiftS S0 v0 with hSdef
  set lamT := SCHeat.shiftL (fun w => lam (wlab G d sl r w)) v0 with hlTdef
  set Iocc := ((occW G d sl lam I r σ).filter (fun γ => v0 <+: γ)).image (fun γ => γ.drop v0.length) with hIoccdef
  set j_sp := commonPrefixLen sp γ_in - 1 with hjspdef
  intro z hzS hzlab l hzl a ha s hs_flt
  obtain ⟨hs_lev, hza_pref⟩ := mem_filter.1 hs_flt
  set T1 := SCHeat.trunc1 S l (SCHeat.lev (l + 1) Iocc) with hT1def
  have hR4 : 4 ≤ R := le_trans hR1_4 hR
  have hR1_le : (1 : ℝ) ≤ (R : ℝ) := by exact_mod_cast (show 1 ≤ R by omega)
  have hsqR1 : (1 : ℝ) ≤ Real.sqrt (R : ℝ) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hR1_le
  -- Check `v0 ++ z = pword G d sl γ_in`!
  have hv0z_S0 : v0 ++ z ∈ S0 := (mem_shiftS_iff S0 v0 z).1 hzS
  obtain ⟨γ_z, hγ_z, hp_z, hlab_z, _, _, _⟩ := freeS_word_path G sl hspec.tree σ hv0z_S0
  have hγz_eq : γ_z = γ_in := hspec.tree.uniq γ_z hγ_z γ_in hγ_in (hlab_z.symm.trans hzlab)
  have hp_γin : pword G d sl γ_in = v0 ++ z := hγz_eq ▸ hp_z
  set M_in := γ_in.length - 1 with hMindef
  have hMin_eq : v0.length + z.length = M_in := by
    have := congrArg List.length hp_γin
    rw [pword_length G d sl (ne_nil_of_mem_ipath G hγ_in), List.length_append] at this
    exact this.symm
  -- Check `l ≤ M * R` (from `s ∈ level T1 l ⊆ S` and `hspec.len_bound`)!
  have hsS : s ∈ S := (mem_filter.1 (mem_filter.1 (mem_filter.1 hs_lev).1).1).1
  have hslen : s.length = l := (mem_filter.1 hs_lev).2
  have hl_MR : (l : ℝ) ≤ M * (R : ℝ) := by
    obtain ⟨γ_s, hγ_s, hp_s, _, hlen_s, _, _⟩ := freeS_word_path G sl hspec.tree σ ((mem_shiftS_iff S0 v0 s).1 hsS)
    have h1 : l ≤ γ_s.length - 1 := by simp [hslen] at hlen_s; omega
    exact (Nat.cast_le.2 h1).trans (hspec.len_bound γ_s hγ_s)
  have hjsp_MR : (j_sp : ℝ) ≤ M * (R : ℝ) := by
    have hcp_le : ∀ l₁ l₂ : List V, commonPrefixLen l₁ l₂ ≤ l₂.length := by
      intro l₁
      induction l₁ with
      | nil => intro l₂; simp [commonPrefixLen]
      | cons x xs ih =>
        intro l₂
        cases l₂ with
        | nil => simp [commonPrefixLen]
        | cons y ys =>
          simp only [commonPrefixLen]; split_ifs
          · have := ih ys; simp; omega
          · exact Nat.zero_le _
    have h1 : j_sp ≤ γ_in.length - 1 := by have := hcp_le sp γ_in; omega
    exact (Nat.cast_le.2 h1).trans (hspec.len_bound γ_in hγ_in)
  -- Helper: `((d : ℝ)⁻¹) ^ l = (d : ℝ) ^ (-(l : ℝ))` and `exp (x * log d) = d ^ x`.
  have hinv_pow : ((d : ℝ)⁻¹) ^ l = (d : ℝ) ^ (-(l : ℝ)) := by
    rw [inv_pow, Real.rpow_neg hdpos.le, Real.rpow_natCast]
  have hexp_d : ∀ x : ℝ, Real.exp (x * Real.log (d : ℝ)) = (d : ℝ) ^ x := fun x => by
    rw [Real.rpow_def_of_pos hdpos, mul_comm]
  constructor
  · -- **(Part 1) `h2RoughBound`**:
    unfold h2RoughBound
    have hsum_r := hIco V G hR4 sl hcrit hlo hspec σ v0 l s hs_lev 0 l (Nat.zero_le l) le_rfl
    simp only [Nat.Ico_zero_eq_range, Nat.sub_zero] at hsum_r
    have hexp_le : K_h2 * ∑ t ∈ range l, SCHeat.thetaInf d T1 lamT l (s.take t) ≤
        A ^ 2 / (4 * α_z) + A ^ 2 * M / α_z + A + ζ * Real.log (d : ℝ) * (l : ℝ) := by
      have h1 : K_h2 * ∑ t ∈ range l, SCHeat.thetaInf d T1 lamT l (s.take t) ≤
          A * Real.sqrt (l : ℝ) + A * ((l : ℝ) / Real.sqrt (R : ℝ)) + A := by
        have hmul := mul_le_mul_of_nonneg_left hsum_r hKh2
        rw [← mul_assoc, ← hAdef] at hmul; linarith only [hmul]
      have h2 := sqrt_le_lin_add_const hαz hA0' (Nat.cast_nonneg l)
      have h3 := r_dichotomy hM0 hαz hA0' (Nat.cast_nonneg l) hR1_le hl_MR
      have h2α : 2 * α_z = ζ * Real.log (d : ℝ) := by rw [hαzdef]; ring
      nlinarith only [h1, h2, h3, h2α]
    calc C_h2 * ((d : ℝ)⁻¹) ^ l * Real.exp (K_h2 * ∑ t ∈ range l, SCHeat.thetaInf d T1 lamT l (s.take t))
        ≤ C_h2 * ((d : ℝ)⁻¹) ^ l *
            Real.exp (A ^ 2 / (4 * α_z) + A ^ 2 * M / α_z + A + ζ * Real.log (d : ℝ) * (l : ℝ)) := by
          gcongr
      _ = C_rough * ((d : ℝ) ^ (-(l : ℝ)) * (d : ℝ) ^ (ζ * (l : ℝ))) := by
          rw [Real.exp_add, hinv_pow, show ζ * Real.log (d : ℝ) * (l : ℝ) = (ζ * (l : ℝ)) * Real.log (d : ℝ) by ring,
            hexp_d, hCrdef]; ring
      _ = C_rough * (d : ℝ) ^ (-(1 - ζ) * (l : ℝ)) := by
          rw [← Real.rpow_add hdpos]; congr 2; ring
      _ ≤ max C_rough C_shell * (d : ℝ) ^ (-(1 - ζ) * (l : ℝ)) := by
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_pos_of_pos hdpos _).le
  · -- **(Part 2) `h2ShellBound`**:
    set β_eff := if l = z.length then (SCHeat.lev l Iocc).erase z else SCHeat.lev l Iocc with hβdef
    have hlamT1 : ∀ w ∈ T1, 0 ≤ lamT w ∧ lamT w ≤ lamc d := fun w hw =>
      freeS_lam_bounds G hd sl hlo hspec.tree σ _
        ((mem_shiftS_iff S0 v0 w).1 (mem_filter.1 (mem_filter.1 hw).1).1)
    -- Step A: pull `exp(K_h2 * ∑ t' ∈ range l, thetaB ...)` out of `h2ShellBound` using `epsH_suffix_sum`!
    have hpull : h2ShellBound d h₀ C_h2 K_h2 T1 lamT l β_eff s ≤
        C_h2 * C_T * ((d : ℝ)⁻¹) ^ l *
          Real.exp (K_h2 * ∑ t' ∈ range l, SCHeat.thetaB d T1 lamT l β_eff (s.take t')) := by
      unfold h2ShellBound
      have hterm : ∀ t ∈ range (l - h₀ + 1),
          SCHeat.epsH d C_h2 h₀ (l - t) *
            Real.exp (K_h2 * ∑ t' ∈ range t, SCHeat.thetaB d T1 lamT l β_eff (s.take t') +
              K_h2 * ∑ t' ∈ Ioo t l, SCHeat.thetaInf d T1 lamT l (s.take t')) ≤
          SCHeat.epsH d C_h2 h₀ (l - t) *
            Real.exp (K_h2 * C_suf * (Real.sqrt (((l - t : ℕ) : ℝ)) +
              ((l - t : ℕ) : ℝ) / Real.sqrt (R : ℝ) + 1)) *
            Real.exp (K_h2 * ∑ t' ∈ range l, SCHeat.thetaB d T1 lamT l β_eff (s.take t')) := by
        intro t ht
        have htl : t ≤ l := by simp at ht; omega
        have heps0 : 0 ≤ SCHeat.epsH d C_h2 h₀ (l - t) := by unfold SCHeat.epsH; split_ifs <;> positivity
        have hpref_mono : ∑ t' ∈ range t, SCHeat.thetaB d T1 lamT l β_eff (s.take t') ≤
            ∑ t' ∈ range l, SCHeat.thetaB d T1 lamT l β_eff (s.take t') :=
          sum_le_sum_of_subset_of_nonneg (range_mono htl) (fun _ _ _ => SCHeat.thetaB_nonneg _ _ _ _ _ _)
        have hsuf_b : ∑ t' ∈ Ioo t l, SCHeat.thetaInf d T1 lamT l (s.take t') ≤
            C_suf * (Real.sqrt (((l - t : ℕ) : ℝ)) + ((l - t : ℕ) : ℝ) / Real.sqrt (R : ℝ) + 1) := by
          by_cases hlt : t + 1 ≤ l
          · have hIoo : Ioo t l = Ico (t + 1) l := rfl
            rw [hIoo]
            have h1 := hIco V G hR4 sl hcrit hlo hspec σ v0 l s hs_lev (t + 1) l hlt le_rfl
            refine h1.trans (mul_le_mul_of_nonneg_left ?_ hCsuf0)
            have hle : ((l - (t + 1) : ℕ) : ℝ) ≤ ((l - t : ℕ) : ℝ) := by exact_mod_cast (show l - (t + 1) ≤ l - t by omega)
            gcongr
          · have hem : Ioo t l = ∅ := by ext x; simp; omega
            rw [hem, sum_empty]; positivity
        rw [Real.exp_add, mul_comm (Real.exp (K_h2 * ∑ t' ∈ range t, _)), ← mul_assoc]
        refine mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) heps0)
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hpref_mono hKh2)) (Real.exp_pos _).le (by positivity)
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hsuf_b hKh2
      calc C_h2 * ((d : ℝ)⁻¹) ^ l * ∑ t ∈ range (l - h₀ + 1), _
          ≤ C_h2 * ((d : ℝ)⁻¹) ^ l * ∑ t ∈ range (l - h₀ + 1),
              SCHeat.epsH d C_h2 h₀ (l - t) *
                Real.exp (K_h2 * C_suf * (Real.sqrt (((l - t : ℕ) : ℝ)) +
                  ((l - t : ℕ) : ℝ) / Real.sqrt (R : ℝ) + 1)) *
                Real.exp (K_h2 * ∑ t' ∈ range l, SCHeat.thetaB d T1 lamT l β_eff (s.take t')) := by
            refine mul_le_mul_of_nonneg_left (sum_le_sum hterm) (by positivity)
        _ = C_h2 * ((d : ℝ)⁻¹) ^ l *
              (∑ t ∈ range (l - h₀ + 1), SCHeat.epsH d C_h2 h₀ (l - t) *
                Real.exp (K_h2 * C_suf * (Real.sqrt (((l - t : ℕ) : ℝ)) +
                  ((l - t : ℕ) : ℝ) / Real.sqrt (R : ℝ) + 1))) *
              Real.exp (K_h2 * ∑ t' ∈ range l, SCHeat.thetaB d T1 lamT l β_eff (s.take t')) := by
            rw [← sum_mul]; ring
        _ ≤ C_h2 * ((d : ℝ)⁻¹) ^ l * C_T *
              Real.exp (K_h2 * ∑ t' ∈ range l, SCHeat.thetaB d T1 lamT l β_eff (s.take t')) := by
            have hT := hTsum R hR l
            rw [hAdef] at hT
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hT (by positivity)) (Real.exp_pos _).le
        _ = C_h2 * C_T * ((d : ℝ)⁻¹) ^ l *
              Real.exp (K_h2 * ∑ t' ∈ range l, SCHeat.thetaB d T1 lamT l β_eff (s.take t')) := by ring
    -- Step B: bound `∑ t' ∈ range l, thetaB d T1 lamT l β_eff (s.take t')`!
    -- Split `range l` into `{0, l-1}` (bad endpoints), `Ico 0 a1` (spine), `Ico (max 1 a1) (min a (l-1))` (tested), `Ico a l` (unshared).
    set t_reg := j_sp + 1 - v0.length with htregdef
    set a1 := min a t_reg with ha1def
    set β_full := SCHeat.lev l Iocc with hβfdef
    have hβf_sub : β_full ⊆ SCHeat.level T1 l :=
      lev_Iocc_sub_level_trunc1 G sl hlam0 hspec.tree hσ v0 l
    -- Erase-diff on `1 ≤ t' ≤ l - 2`:
    have herase_pt : ∀ t' ∈ range l,
        SCHeat.thetaB d T1 lamT l β_eff (s.take t') ≤
          (if t' = 0 ∨ t' = l - 1 then (1 : ℝ) else
            SCHeat.thetaB d T1 lamT l β_full (s.take t') +
              2 * am_A0 d * (rhoC d) ^ (l - 2 - t')) := by
      intro t' ht'
      have ht'l : t' < l := mem_range.1 ht'
      split_ifs with hend
      · exact thetaB_le_one hd T1 lamT hlamT1 l β_eff (s.take t')
      · push Not at hend
        have hlen_tk : (s.take t').length = t' := by simp [Nat.min_eq_left (by omega : t' ≤ s.length)]
        rw [hβdef]
        split_ifs with hlz
        · have he := thetaB_erase_le G hd hdeg sl hlo hspec.tree σ v0 z hlz.symm (s.take t')
            (by omega) (by omega)
          rwa [hlen_tk] at he
        · exact le_add_of_nonneg_right (mul_nonneg (by linarith only [hA0]) (pow_nonneg hρpos.le _))
    have hsum_erase : ∑ t' ∈ range l, SCHeat.thetaB d T1 lamT l β_eff (s.take t') ≤
        (2 + 2 * am_A0 d / (1 - rhoC d)) +
        ∑ t' ∈ range a1, SCHeat.thetaB d T1 lamT l β_full (s.take t') +
        ∑ t' ∈ Ico (max 1 a1) (min a (l - 1)), SCHeat.thetaB d T1 lamT l β_full (s.take t') +
        ∑ t' ∈ Ico a l, SCHeat.thetaB d T1 lamT l β_full (s.take t') := by
      have hite0 : ∀ (P : Prop) [Decidable P] (x : ℝ), 0 ≤ x → 0 ≤ if P then x else 0 :=
        fun P _ x hx => by split_ifs; exact hx; exact le_rfl
      have hterm_all : ∀ t' ∈ range l,
          SCHeat.thetaB d T1 lamT l β_eff (s.take t') ≤
            (if t' = 0 then (1 : ℝ) else 0) + (if t' = l - 1 then (1 : ℝ) else 0) +
            (if t' + 2 ≤ l then 2 * am_A0 d * (rhoC d) ^ (l - 2 - t') else 0) +
            (if t' ∈ range a1 then SCHeat.thetaB d T1 lamT l β_full (s.take t') else 0) +
            (if t' ∈ Ico (max 1 a1) (min a (l - 1)) then SCHeat.thetaB d T1 lamT l β_full (s.take t') else 0) +
            (if t' ∈ Ico a l then SCHeat.thetaB d T1 lamT l β_full (s.take t') else 0) := by
        intro t' ht'
        have ht'l : t' < l := mem_range.1 ht'
        have hnn_tb := SCHeat.thetaB_nonneg d T1 lamT l β_full (s.take t')
        have hnn_er : 0 ≤ 2 * am_A0 d * (rhoC d) ^ (l - 2 - t') :=
          mul_nonneg (by linarith only [hA0]) (pow_nonneg hρpos.le _)
        have h1_nn : 0 ≤ if t' = 0 then (1 : ℝ) else 0 := hite0 _ 1 zero_le_one
        have h2_nn : 0 ≤ if t' = l - 1 then (1 : ℝ) else 0 := hite0 _ 1 zero_le_one
        have h3_nn : 0 ≤ if t' + 2 ≤ l then 2 * am_A0 d * (rhoC d) ^ (l - 2 - t') else 0 := hite0 _ _ hnn_er
        have h4_nn : 0 ≤ if t' ∈ range a1 then SCHeat.thetaB d T1 lamT l β_full (s.take t') else 0 := hite0 _ _ hnn_tb
        have h5_nn : 0 ≤ if t' ∈ Ico (max 1 a1) (min a (l - 1)) then SCHeat.thetaB d T1 lamT l β_full (s.take t') else 0 := hite0 _ _ hnn_tb
        have h6_nn : 0 ≤ if t' ∈ Ico a l then SCHeat.thetaB d T1 lamT l β_full (s.take t') else 0 := hite0 _ _ hnn_tb
        have hp := herase_pt t' ht'
        by_cases h0 : t' = 0
        · rw [if_pos (Or.inl h0)] at hp
          have h1_eq : (if t' = 0 then (1 : ℝ) else 0) = 1 := if_pos h0
          linarith only [hp, h1_eq, h2_nn, h3_nn, h4_nn, h5_nn, h6_nn]
        · by_cases hl1 : t' = l - 1
          · rw [if_pos (Or.inr hl1)] at hp
            have h2_eq : (if t' = l - 1 then (1 : ℝ) else 0) = 1 := if_pos hl1
            linarith only [hp, h1_nn, h2_eq, h3_nn, h4_nn, h5_nn, h6_nn]
          · rw [if_neg (show ¬ (t' = 0 ∨ t' = l - 1) by omega)] at hp
            have h3_eq : (if t' + 2 ≤ l then 2 * am_A0 d * (rhoC d) ^ (l - 2 - t') else 0) =
                2 * am_A0 d * (rhoC d) ^ (l - 2 - t') := if_pos (by omega)
            have hcov : t' ∈ range a1 ∨ t' ∈ Ico (max 1 a1) (min a (l - 1)) ∨ t' ∈ Ico a l := by
              simp only [mem_range, mem_Ico]; omega
            rcases hcov with hc | hc | hc
            · have h4_eq : (if t' ∈ range a1 then SCHeat.thetaB d T1 lamT l β_full (s.take t') else 0) =
                  SCHeat.thetaB d T1 lamT l β_full (s.take t') := if_pos hc
              linarith only [hp, h1_nn, h2_nn, h3_eq, h4_eq, h5_nn, h6_nn]
            · have h5_eq : (if t' ∈ Ico (max 1 a1) (min a (l - 1)) then SCHeat.thetaB d T1 lamT l β_full (s.take t') else 0) =
                  SCHeat.thetaB d T1 lamT l β_full (s.take t') := if_pos hc
              linarith only [hp, h1_nn, h2_nn, h3_eq, h4_nn, h5_eq, h6_nn]
            · have h6_eq : (if t' ∈ Ico a l then SCHeat.thetaB d T1 lamT l β_full (s.take t') else 0) =
                  SCHeat.thetaB d T1 lamT l β_full (s.take t') := if_pos hc
              linarith only [hp, h1_nn, h2_nn, h3_eq, h4_nn, h5_nn, h6_eq]
      refine (sum_le_sum hterm_all).trans ?_
      simp only [sum_add_distrib]
      have hs0 : ∑ t' ∈ range l, (if t' = 0 then (1 : ℝ) else 0) ≤ 1 := by
        rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
      have hsl1 : ∑ t' ∈ range l, (if t' = l - 1 then (1 : ℝ) else 0) ≤ 1 := by
        rw [Finset.sum_ite_eq']; split_ifs <;> norm_num
      have hser : ∑ t' ∈ range l, (if t' + 2 ≤ l then 2 * am_A0 d * (rhoC d) ^ (l - 2 - t') else 0) ≤
          2 * am_A0 d / (1 - rhoC d) := by
        rw [← Finset.sum_filter]
        have hinj : Set.InjOn (fun t' => l - 2 - t') (((range l).filter (fun t' => t' + 2 ≤ l)) : Set ℕ) := by
          intro t₁ h1 t₂ h2 heq; dsimp only at heq; simp only [mem_coe, mem_filter] at h1 h2; omega
        rw [← mul_sum, ← Finset.sum_image (f := fun k => (rhoC d) ^ k) hinj]
        have hsub_r : ((range l).filter (fun t' => t' + 2 ≤ l)).image (fun t' => l - 2 - t') ⊆ range (l + 1) := by
          intro k hk; obtain ⟨t', _, rfl⟩ := mem_image.1 hk; exact mem_range.2 (by omega)
        calc 2 * am_A0 d * ∑ k ∈ ((range l).filter (fun t' => t' + 2 ≤ l)).image (fun t' => l - 2 - t'), (rhoC d) ^ k
            ≤ 2 * am_A0 d * ∑ k ∈ range (l + 1), (rhoC d) ^ k :=
              mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hsub_r (fun _ _ _ => pow_nonneg hρpos.le _)) (by linarith only [hA0])
          _ ≤ 2 * am_A0 d * (1 - rhoC d)⁻¹ := mul_le_mul_of_nonneg_left (geom_sum_le_inv hρpos.le hρlt1 _) (by linarith only [hA0])
          _ = 2 * am_A0 d / (1 - rhoC d) := (div_eq_mul_inv _ _).symm
      have hflt_eq : ∀ (U : Finset ℕ), U ⊆ range l →
          ∑ t' ∈ range l, (if t' ∈ U then SCHeat.thetaB d T1 lamT l β_full (s.take t') else 0) =
          ∑ t' ∈ U, SCHeat.thetaB d T1 lamT l β_full (s.take t') := fun U hU => by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hU]
      rw [hflt_eq (range a1) (range_mono ((min_le_left a t_reg).trans (ha.trans hzl))),
        hflt_eq (Ico (max 1 a1) (min a (l - 1))) (fun x hx => mem_range.2 (by have := (mem_Ico.1 hx).2; have := min_le_right a (l - 1); omega)),
        hflt_eq (Ico a l) (fun x hx => mem_range.2 (mem_Ico.1 hx).2)]
      linarith only [hs0, hsl1, hser]
    -- Piece 1 (spine prefix `range a1`): `K_h2 * ∑_{range a1} thetaB ≤ ε * log d * j_sp + E_sp`.
    have hpiece1 : K_h2 * ∑ t' ∈ range a1, SCHeat.thetaB d T1 lamT l β_full (s.take t') ≤
        ε * Real.log (d : ℝ) * (j_sp : ℝ) + E_sp := by
      have htb_ti : ∑ t' ∈ range a1, SCHeat.thetaB d T1 lamT l β_full (s.take t') ≤
          ∑ t' ∈ Ico 0 a1, SCHeat.thetaInf d T1 lamT l (s.take t') := by
        rw [Nat.Ico_zero_eq_range]
        exact sum_le_sum fun t' _ => SCHeat.thetaB_le_thetaInf d T1 lamT l hβf_sub _
      have ha1_le_l : a1 ≤ l := (min_le_left a t_reg).trans (ha.trans hzl)
      have h1 := htb_ti.trans (hIco V G hR4 sl hcrit hlo hspec σ v0 l s hs_lev 0 a1 (Nat.zero_le _) ha1_le_l)
      simp only [Nat.sub_zero] at h1
      have ha1_le : (a1 : ℝ) ≤ (j_sp : ℝ) + 1 := by
        exact_mod_cast (show a1 ≤ j_sp + 1 by have := min_le_right a t_reg; rw [htregdef] at this; omega)
      have hsq_a1 : Real.sqrt (a1 : ℝ) ≤ Real.sqrt (j_sp : ℝ) + 1 := by
        have hsq : Real.sqrt ((j_sp : ℝ) + 1) ≤ Real.sqrt (j_sp : ℝ) + 1 := by
          have hnn : 0 ≤ Real.sqrt (j_sp : ℝ) := Real.sqrt_nonneg _
          rw [Real.sqrt_le_left (by linarith only [hnn])]
          nlinarith only [hnn, Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) j_sp)]
        exact (Real.sqrt_le_sqrt ha1_le).trans hsq
      have hdiv_a1 : (a1 : ℝ) / Real.sqrt (R : ℝ) ≤ (j_sp : ℝ) / Real.sqrt (R : ℝ) + 1 := by
        have hinv1 : (1 : ℝ) / Real.sqrt (R : ℝ) ≤ 1 := div_le_self zero_le_one hsqR1
        calc (a1 : ℝ) / Real.sqrt (R : ℝ) ≤ ((j_sp : ℝ) + 1) / Real.sqrt (R : ℝ) := by gcongr
          _ = (j_sp : ℝ) / Real.sqrt (R : ℝ) + 1 / Real.sqrt (R : ℝ) := add_div _ _ _
          _ ≤ (j_sp : ℝ) / Real.sqrt (R : ℝ) + 1 := by linarith only [hinv1]
      have h2 := sqrt_le_lin_add_const hαe hA0' (Nat.cast_nonneg j_sp)
      have h3 := r_dichotomy hM0 hαe hA0' (Nat.cast_nonneg j_sp) hR1_le hjsp_MR
      have h4 : K_h2 * ∑ t' ∈ range a1, SCHeat.thetaB d T1 lamT l β_full (s.take t') ≤
          A * Real.sqrt (j_sp : ℝ) + A * ((j_sp : ℝ) / Real.sqrt (R : ℝ)) + 3 * A := by
        have hmul := mul_le_mul_of_nonneg_left h1 hKh2
        rw [← mul_assoc, ← hAdef] at hmul
        nlinarith only [hmul, hsq_a1, hdiv_a1, hA0']
      have h2α : 2 * α_e = ε * Real.log (d : ℝ) := by rw [hαedef]; ring
      rw [hEspdef]; nlinarith only [h4, h2, h3, h2α]
    -- Piece 3 (unshared suffix `Ico a l`): `K_h2 * ∑_{Ico a l} thetaB ≤ ε * log d * (l - a) + E_suf`.
    have hpiece3 : K_h2 * ∑ t' ∈ Ico a l, SCHeat.thetaB d T1 lamT l β_full (s.take t') ≤
        ε * Real.log (d : ℝ) * ((l - a : ℕ) : ℝ) + E_suf := by
      have htb_ti : ∑ t' ∈ Ico a l, SCHeat.thetaB d T1 lamT l β_full (s.take t') ≤
          ∑ t' ∈ Ico a l, SCHeat.thetaInf d T1 lamT l (s.take t') :=
        sum_le_sum fun t' _ => SCHeat.thetaB_le_thetaInf d T1 lamT l hβf_sub _
      have h1 := htb_ti.trans (hIco V G hR4 sl hcrit hlo hspec σ v0 l s hs_lev a l (ha.trans hzl) le_rfl)
      have hla_MR : ((l - a : ℕ) : ℝ) ≤ M * (R : ℝ) :=
        (Nat.cast_le.2 (Nat.sub_le l a)).trans hl_MR
      have h2 := sqrt_le_lin_add_const hαe hA0' (Nat.cast_nonneg (l - a))
      have h3 := r_dichotomy hM0 hαe hA0' (Nat.cast_nonneg (l - a)) hR1_le hla_MR
      have h4 : K_h2 * ∑ t' ∈ Ico a l, SCHeat.thetaB d T1 lamT l β_full (s.take t') ≤
          A * Real.sqrt (((l - a : ℕ) : ℝ)) + A * (((l - a : ℕ) : ℝ) / Real.sqrt (R : ℝ)) + A := by
        have hmul := mul_le_mul_of_nonneg_left h1 hKh2
        rw [← mul_assoc, ← hAdef] at hmul; linarith only [hmul]
      have h2α : 2 * α_e = ε * Real.log (d : ℝ) := by rw [hαedef]; ring
      rw [hEsufdef]; nlinarith only [h4, h2, h3, h2α]
    -- Piece 2 (tested regular middle `Ico (max 1 a1) (min a (l - 1))`):
    -- `exp(K_h2 * ∑_{mid} thetaB) ≤ exp(E_pass + E_fail) * bfac ε μ tl σ`!
    set lo := max 1 a1 with hlodef
    set hi := min a (l - 1) with hhidef
    have hpiece2 : Real.exp (K_h2 * ∑ t' ∈ Ico lo hi, SCHeat.thetaB d T1 lamT l β_full (s.take t')) ≤
        Real.exp (E_pass + E_fail) * bfac ε (SCProb.hcMu G lam) tl σ :=
      batchTreeSpec_tested_mid G hd hR4 sl hlo hlam0 hcrit hspec hγ_in tl htl hσ v0 hp_γin
        hzl ha hs_lev hza_pref hKh2 hCsuf0 hε (hIco V G hR4 sl hcrit hlo hspec σ v0 l s hs_lev)
    -- Combine `hpull`, `hsum_erase`, `hpiece1`, `hpiece2`, `hpiece3`!
    have hcomb_exp : Real.exp (K_h2 * ∑ t' ∈ range l, SCHeat.thetaB d T1 lamT l β_eff (s.take t')) ≤
        Real.exp (E_erase + E_sp + E_suf + E_pass + E_fail) *
          (d : ℝ) ^ (ε * ((j_sp + (l - a) : ℕ) : ℝ)) * bfac ε (SCProb.hcMu G lam) tl σ := by
      have hle_sum : K_h2 * ∑ t' ∈ range l, SCHeat.thetaB d T1 lamT l β_eff (s.take t') ≤
          E_erase + (ε * Real.log (d : ℝ) * (j_sp : ℝ) + E_sp) +
          (K_h2 * ∑ t' ∈ Ico lo hi, SCHeat.thetaB d T1 lamT l β_full (s.take t')) +
          (ε * Real.log (d : ℝ) * ((l - a : ℕ) : ℝ) + E_suf) := by
        have hm := mul_le_mul_of_nonneg_left hsum_erase hKh2
        rw [mul_add, mul_add, mul_add, ← hEerdef] at hm
        linarith only [hm, hpiece1, hpiece3]
      have hrw : E_erase + (ε * Real.log (d : ℝ) * (j_sp : ℝ) + E_sp) +
          (K_h2 * ∑ t' ∈ Ico lo hi, SCHeat.thetaB d T1 lamT l β_full (s.take t')) +
          (ε * Real.log (d : ℝ) * ((l - a : ℕ) : ℝ) + E_suf) =
          (E_erase + E_sp + E_suf) + (ε * ((j_sp + (l - a) : ℕ) : ℝ)) * Real.log (d : ℝ) +
          K_h2 * ∑ t' ∈ Ico lo hi, SCHeat.thetaB d T1 lamT l β_full (s.take t') := by
        push_cast; ring
      calc Real.exp (K_h2 * ∑ t' ∈ range l, SCHeat.thetaB d T1 lamT l β_eff (s.take t'))
          ≤ Real.exp ((E_erase + E_sp + E_suf) + (ε * ((j_sp + (l - a) : ℕ) : ℝ)) * Real.log (d : ℝ) +
              K_h2 * ∑ t' ∈ Ico lo hi, SCHeat.thetaB d T1 lamT l β_full (s.take t')) :=
            Real.exp_le_exp.2 (hrw ▸ hle_sum)
        _ = Real.exp (E_erase + E_sp + E_suf) * (d : ℝ) ^ (ε * ((j_sp + (l - a) : ℕ) : ℝ)) *
              Real.exp (K_h2 * ∑ t' ∈ Ico lo hi, SCHeat.thetaB d T1 lamT l β_full (s.take t')) := by
            rw [Real.exp_add, Real.exp_add, hexp_d]
        _ ≤ Real.exp (E_erase + E_sp + E_suf) * (d : ℝ) ^ (ε * ((j_sp + (l - a) : ℕ) : ℝ)) *
              (Real.exp (E_pass + E_fail) * bfac ε (SCProb.hcMu G lam) tl σ) := by
            gcongr
        _ = Real.exp (E_erase + E_sp + E_suf + E_pass + E_fail) *
              (d : ℝ) ^ (ε * ((j_sp + (l - a) : ℕ) : ℝ)) * bfac ε (SCProb.hcMu G lam) tl σ := by
            have hE : Real.exp (E_erase + E_sp + E_suf) * Real.exp (E_pass + E_fail) =
                Real.exp (E_erase + E_sp + E_suf + E_pass + E_fail) := by
              rw [← Real.exp_add]; congr 1; ring
            calc Real.exp (E_erase + E_sp + E_suf) * (d : ℝ) ^ (ε * ((j_sp + (l - a) : ℕ) : ℝ)) *
                    (Real.exp (E_pass + E_fail) * bfac ε (SCProb.hcMu G lam) tl σ)
                = (Real.exp (E_erase + E_sp + E_suf) * Real.exp (E_pass + E_fail)) *
                    (d : ℝ) ^ (ε * ((j_sp + (l - a) : ℕ) : ℝ)) * bfac ε (SCProb.hcMu G lam) tl σ := by ring
              _ = _ := by rw [hE]
    calc h2ShellBound d h₀ C_h2 K_h2 T1 lamT l β_eff s
        ≤ C_h2 * C_T * ((d : ℝ)⁻¹) ^ l *
            Real.exp (K_h2 * ∑ t' ∈ range l, SCHeat.thetaB d T1 lamT l β_eff (s.take t')) := hpull
      _ ≤ C_h2 * C_T * ((d : ℝ)⁻¹) ^ l *
            (Real.exp (E_erase + E_sp + E_suf + E_pass + E_fail) *
              (d : ℝ) ^ (ε * ((j_sp + (l - a) : ℕ) : ℝ)) * bfac ε (SCProb.hcMu G lam) tl σ) := by
          gcongr
      _ = C_shell * ((d : ℝ) ^ (-(l : ℝ)) * (d : ℝ) ^ (ε * ((j_sp + (l - a) : ℕ) : ℝ))) *
            bfac ε (SCProb.hcMu G lam) tl σ := by
          rw [hinv_pow, hCshdef]; ring
      _ = C_shell * (d : ℝ) ^ (-(l : ℝ) + ε * ((j_sp + (l - a) : ℕ) : ℝ)) *
            bfac ε (SCProb.hcMu G lam) tl σ := by
          rw [← Real.rpow_add hdpos]
      _ ≤ max C_rough C_shell * (d : ℝ) ^ (-(l : ℝ) + ε * ((j_sp + (l - a) : ℕ) : ℝ)) *
            bfac ε (SCProb.hcMu G lam) tl σ := by
          have hbf0 : 0 ≤ bfac ε (SCProb.hcMu G lam) tl σ :=
            le_trans zero_le_one (bfac_ge_one_and_mem hd ε (SCProb.hcMu G lam) tl σ).1
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_pos_of_pos hdpos _).le) hbf0

end specBoundsGlobal

/-! ## Section 7: `(J11)` test-list sharing and final assembly `N.coef_d5_proof` -/

section finalAsm

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma regAnchor_exists_fwdPath {d R : ℕ} (hd : 2 ≤ d) {O I : Finset V} {y p_y : V} {D_y : ℕ}
    (ha : RegAnchor G d O R I y p_y D_y) :
    ∀ m < D_y, ∃ q ∈ SCLarge.fwdPaths G p_y y m,
      (kidsF G (q.getD m p_y) (q.getLastD p_y)).Nonempty := by
  intro m
  induction m generalizing y p_y D_y with
  | zero =>
    intro _
    refine ⟨[p_y, y], fwdPaths_zero_mem G ha.2.2.2.1, ?_⟩
    simpa using Finset.card_pos.1 (by rw [regAnchor_kidsF_card G ha]; omega)
  | succ m ih =>
    intro hm
    have hD2 : 2 ≤ D_y := by omega
    obtain ⟨z, hz⟩ := Finset.card_pos.1 (by rw [regAnchor_kidsF_card G ha]; omega)
    have ha_z := regAnchor_step G ha hD2 hz
    obtain ⟨q', hq', hne'⟩ := ih ha_z (by omega)
    obtain ⟨hp, hlast, hprev⟩ := regAnchor_cons_fwdPath G ha hD2 hz (by omega) hq'
    exact ⟨p_y :: q', hp, by rwa [hprev, hlast]⟩

/-- `anchorDepth` of every non-root vertex in `I_w` equals its `anchorDepth` in `bInt k`, so the
shared `specTstList` of `γ_in` in `bInt k` contains all tests needed for `γ_w = γ_in.drop i` in `I_w`! -/
lemma Iw_tests_in_bInt_specTstList {d : ℕ} (hd : 2 ≤ d) (sl : Walks.SlotLabel G d)
    {lamLo Cb c0 : ℝ} {K R : ℕ} (hc0 : 0 < c0) (hR : 2 ≤ R)
    {lam : V → ℝ} {O : Finset V} {W : V → ℝ} {a₀ x : V}
    (hRow : RowOK G d lamLo Cb lam O W a₀ x)
    {θ : RPar K (nbMax c0)} (hθ : θ ∈ parSet c0 K R)
    {k : ℕ} (hk : k < nBat R θ)
    {u : List V} (hu : u ∈ rtPre G a₀ x (batAt R θ k).start)
    (hlive : liveAt G d c0 W O R θ a₀ x u k)
    {i : ℕ} (hi : i ∈ Icc 1 (batAt R θ k).len)
    {w : List V} (hw : w ∈ extSet G a₀ x u i)
    {γ_in : List V} (hγ_in : γ_in ∈ ipath G (bInt G R θ a₀ x u k) (vtx x u (batAt R θ k).start))
    {γ_w : List V}
    (hγ_w : γ_w ∈ ipath G (fwdSet G (vtx x w ((batAt R θ k).start + i - 1))
      (vtx x w ((batAt R θ k).start + i)) ((batAt R θ k).dep - i))
      (vtx x w ((batAt R θ k).start + i)))
    (hlast : γ_w.getLastD (vtx x w ((batAt R θ k).start + i)) =
      γ_in.getLastD (vtx x u (batAt R θ k).start)) :
    let hspec_b := bInt_spec G hc0 hR hRow hθ hk hu hlive
    let hspec_w := Iw_spec G hc0 hR hRow hθ hk hu hlive hi hw
    let r_w := vtx x w ((batAt R θ k).start + i)
    ∀ idx (hidx1 : commonPrefixLen [r_w] γ_w - 1 + 1 ≤ idx) (hidx2 : idx < γ_w.length),
      ∀ c_v ∈ kidsF G (γ_w[idx - 1]'(by omega)) (γ_w[idx]'hidx2),
      ∀ m, max 1 (γ_w.length - 1 - idx - 1) ≤ m →
        m < anchorDepth G hspec_w (γ_w[idx]'hidx2) →
        ⟨γ_w[idx]'hidx2, c_v, regCut G d sl (γ_w[idx]'hidx2) c_v m, m⟩ ∈
          specTstList G sl hspec_b γ_in := by
  dsimp only
  set hspec_b := bInt_spec G hc0 hR hRow hθ hk hu hlive
  set hspec_w := Iw_spec G hc0 hR hRow hθ hk hu hlive hi hw
  set st := (batAt R θ k).start with hstdef
  set T_k := (batAt R θ k).dep with hTkdef
  set p_k := prd a₀ u st with hpkdef
  set r_b := vtx x u st with hrbdef
  set r_w := vtx x w (st + i) with hrwdef
  set p_w := vtx x w (st + i - 1) with hpwdef
  set I_w := fwdSet G p_w r_w (T_k - i) with hIwdef
  obtain ⟨hi_lt_len, hγw_eq⟩ := Iw_path_eq_drop G hc0 hR hRow hθ hk hu hlive hi hw hγ_in hγ_w hlast
  have hbnd := batAt_bounds hc0 (by omega) hθ hk
  have hi1 : 1 ≤ i := (mem_Icc.1 hi).1
  have hilen : i ≤ (batAt R θ k).len := (mem_Icc.1 hi).2
  have hu_len : u.length = st + 1 := (rtPre_props G hu).2.2.2.1
  have hw_rt : w ∈ rtPre G a₀ x (st + i) := by
    unfold extSet at hw; rw [mem_filter] at hw; simpa [hu_len] using hw.1
  have hu_pref_w : u <+: w := (mem_filter.1 hw).2
  have hw_len := (rtPre_props G hw_rt).2.2.2.1
  have hvtx_u_w : ∀ t ≤ st, vtx x w t = vtx x u t := fun t ht => by
    obtain ⟨suf, rfl⟩ := hu_pref_w
    rw [vtx_eq_getElem (by simp [hu_len]; omega), List.getElem_append_left (by omega),
      vtx_eq_getElem (by omega)]
  have hprd_u_w : prd a₀ w st = p_k := by
    by_cases hst0 : st = 0
    · simp [hst0, prd, hpkdef]
    · rw [hpkdef, prd_eq_getElem (by omega) (by omega), prd_eq_getElem (by omega) (by omega)]
      obtain ⟨suf, rfl⟩ := hu_pref_w; exact List.getElem_append_left (by omega)
  have hfwd_k : chkFwd G d O (insert a₀ (retInt G R θ a₀ x u k)) p_k r_b (3 * R) := (hlive k le_rfl).2.2
  have hpk_inc : p_k ∈ insert a₀ (retInt G R θ a₀ x u k) := by
    have := prd_mem_inc_gen G hc0 (by omega) hθ hRow.dart (k' := k) (le_of_lt hk) hu
      (by simp [Nat.ne_of_lt hk, hstdef])
    simpa [Nat.ne_of_lt hk, hpkdef] using this
  set q_w := routeSeg a₀ w st i with hqwdef
  have hqw_mem : q_w ∈ SCLarge.fwdPaths G p_k r_b i := by
    have h := routeSeg_mem_fwdPaths G hRow.dart hw_rt (t₀ := st) (j := i) le_rfl
    rwa [hprd_u_w, hvtx_u_w st le_rfl] at h
  have hqw_last : q_w.getLastD p_k = r_w := routeSeg_getLastD (a₀ := a₀) hw_len le_rfl p_k
  have hqw_prev : q_w.getD i p_k = p_w := by
    have h := routeSeg_prev (a₀ := a₀) (x := x) hw_len (t₀ := st) (j := i) le_rfl p_k
    rw [prd_eq_getElem (by omega) (by omega), ← vtx_eq_getElem (by omega)] at h; exact h
  have hIw_sub : I_w ⊆ bInt G R θ a₀ x u k := by
    intro y hy
    have h1 := (fwdSet_subtree_iff G hfwd_k hpk_inc hqw_mem (by omega) hbnd.2.2.2).1
      (by rw [hqw_prev, hqw_last]; exact hy)
    obtain ⟨j, hjT, q2, hq2, _, rfl⟩ := h1
    unfold bInt; apply mem_union_right
    unfold fwdSet; rw [mem_biUnion]
    exact ⟨j, mem_range.2 hjT, mem_image.2 ⟨q2, hq2, rfl⟩⟩
  -- Every vertex `y ∈ I_w` lies at depth `≥ 1` in `F_k`, hence `y ∉ u.reverse`!
  have hIw_not_sp : ∀ y ∈ I_w, y ∉ u.reverse := by
    intro y hy hyu
    have hy_in_u : y ∈ u := List.mem_reverse.1 hyu
    have h1 := (fwdSet_subtree_iff G hfwd_k hpk_inc hqw_mem (by omega) hbnd.2.2.2).1
      (by rw [hqw_prev, hqw_last]; exact hy)
    obtain ⟨j, hjT, q2, hq2, hpref2, hq2last⟩ := h1
    have hj1 : 1 ≤ j := by
      have hlen1 := hpref2.length_le
      have hlen_qw := (fwdPaths_props G hqw_mem).2.2.2.1
      have hlen_q2 := (fwdPaths_props G hq2).2.2.2.1
      omega
    obtain ⟨t, ht, hqt⟩ := List.mem_iff_getElem.1 hy_in_u
    by_cases htst : t = st
    · subst htst
      have hy_rb : y = r_b := by rw [← hqt, ← vtx_eq_getElem ht]
      have heq := hfwd_k.2.1 j (by omega) 0 (by omega) q2 hq2 [p_k, r_b]
        (fwdPaths_zero_mem G (rtPre_adj_prd_vtx G hRow.dart hu le_rfl)) (hq2last.trans hy_rb)
      have hl2 := (fwdPaths_props G hq2).2.2.2.1
      have := congrArg List.length heq; simp [hl2] at this; omega
    · -- `t < st` ⇒ `u[t] ∈ retInt k ⊆ Inc_k`, contradicting `hfwd_k.2.2`!
      have ht_lt : t < st := by omega
      have hu_ret : u[t]'ht ∈ retInt G R θ a₀ x u k := by
        obtain ⟨k', hk'k, hk'1, hk'2⟩ := exists_bat_of_lt hc0 (by omega) hθ hk ht_lt
        have hk'n : k' < nBat R θ := by omega
        have hc := batches_contig hc0 (by omega) hθ
        have hlen_b : (batches R θ).length = nBat R θ := rfl
        have hst_le : (batAt R θ k').start + (batAt R θ k').len ≤ st := by
          have hstep : (batAt R θ k').start + (batAt R θ k').len = (batAt R θ (k' + 1)).start := by
            rw [batAt_eq_getElem R θ hk'n, batAt_eq_getElem R θ (by omega)]
            exact hc.step k' (by rw [hlen_b]; omega)
          rw [hstep, hstdef, batAt_eq_getElem R θ (by omega), batAt_eq_getElem R θ hk]
          exact hc.mono_start (by rw [hlen_b]; omega) (by rw [hlen_b]; exact hk) (by omega)
        have hseg := routeSeg_mem_fwdPaths G hRow.dart hu (t₀ := (batAt R θ k').start)
          (j := t - (batAt R θ k').start) (by omega)
        have hseg_last : (routeSeg a₀ u (batAt R θ k').start (t - (batAt R θ k').start)).getLastD
            (prd a₀ u (batAt R θ k').start) = u[t]'ht := by
          rw [routeSeg_getLastD (x := x) hu_len (by omega), Nat.add_sub_cancel' hk'1, vtx_eq_getElem ht]
        have hb' := batAt_bounds hc0 (by omega) hθ hk'n
        unfold retInt; rw [mem_biUnion]
        refine ⟨k', mem_range.2 hk'k, mem_sdiff.2 ⟨?_, ?_⟩⟩
        · unfold fwdSet; rw [mem_biUnion]
          exact ⟨t - (batAt R θ k').start, mem_range.2 (by omega), mem_image.2 ⟨_, hseg, hseg_last⟩⟩
        · intro hD
          have hfwd' : chkFwd G d O (insert a₀ (retInt G R θ a₀ x u k'))
              (prd a₀ u (batAt R θ k').start) (vtx x u (batAt R θ k').start) (3 * R) :=
            (hlive k' (le_of_lt hk'k)).2.2
          have hpk' : prd a₀ u (batAt R θ k').start ∈ insert a₀ (retInt G R θ a₀ x u k') := by
            have := prd_mem_inc_gen G hc0 (by omega) hθ hRow.dart (k' := k') (le_of_lt hk'n) hu
              (by simp [Nat.ne_of_lt hk'n]; rw [hstdef, batAt_eq_getElem R θ hk'n, batAt_eq_getElem R θ hk]; exact hc.mono_start (by rw [hlen_b]; exact hk'n) (by rw [hlen_b]; exact hk) (le_of_lt hk'k))
            simpa [Nat.ne_of_lt hk'n] using this
          have hqn := routeSeg_mem_fwdPaths G hRow.dart hu (t₀ := (batAt R θ k').start)
            (j := (batAt R θ k').len) hst_le
          have hqn_last : (routeSeg a₀ u (batAt R θ k').start (batAt R θ k').len).getLastD
              (prd a₀ u (batAt R θ k').start) =
              vtx x u ((batAt R θ k').start + (batAt R θ k').len) :=
            routeSeg_getLastD hu_len hst_le (prd a₀ u (batAt R θ k').start)
          have hqn_prev : (routeSeg a₀ u (batAt R θ k').start (batAt R θ k').len).getD
              (batAt R θ k').len (prd a₀ u (batAt R θ k').start) =
              prd a₀ u ((batAt R θ k').start + (batAt R θ k').len) :=
            routeSeg_prev (x := x) hu_len hst_le (prd a₀ u (batAt R θ k').start)
          have hsubD := (fwdSet_subtree_iff G hfwd' hpk' hqn (by omega) hb'.2.2.2).1
            (by rw [hqn_prev, hqn_last]; exact hD)
          obtain ⟨j2, hj2, q3, hq3, hpref3, hq3last⟩ := hsubD
          have heq := hfwd'.2.1 (t - (batAt R θ k').start) (by omega) j2 (by omega) _ hseg q3 hq3
            (hseg_last.trans hq3last.symm)
          have hl1 := (fwdPaths_props G hseg).2.2.2.1
          have hl2 := (fwdPaths_props G hqn).2.2.2.1
          have hl3 := hpref3.length_le
          rw [← heq, hl1, hl2] at hl3; omega
      have hnotInc := (hfwd_k.2.2 j hj1 (by omega) q2 hq2).2.1
      rw [hq2last, ← hqt] at hnotInc
      exact hnotInc (mem_insert_of_mem hu_ret)
  -- Now prove the membership for any `idx` in `γ_w`!
  intro idx hidx1 hidx2 c_v hc_v m hm1 hm2
  have hcp_w : commonPrefixLen [r_w] γ_w = 1 := by
    have hh := ((mem_ipath G).1 hγ_w).1.1
    cases γ_w with | nil => simp at hh | cons a t =>
      simp only [List.head?_cons, Option.some.injEq] at hh; simp [commonPrefixLen, hh]
  have hidx_pos : 1 ≤ idx := by rw [← hstdef, ← hrwdef, hcp_w] at hidx1; omega
  have hidx_b_lt : i + idx < γ_in.length := by rw [hγw_eq, List.length_drop] at hidx2; omega
  have hγw_el : γ_w[idx]'hidx2 = γ_in[i + idx]'hidx_b_lt := by
    simp only [hγw_eq, List.getElem_drop]
  have hγw_prev : γ_w[idx - 1]'(by omega) = γ_in[i + idx - 1]'(by omega) := by
    simp only [hγw_eq, List.getElem_drop]; congr 1; omega
  -- `γ_in[i + idx] ∈ I_w`, so `γ_in[i + idx] ∉ u.reverse`!
  have hy_in_Iw : γ_in[i + idx]'hidx_b_lt ∈ I_w := by
    rw [← hγw_el]; exact ((mem_ipath G).1 hγ_w).2 _ (List.getElem_mem hidx2)
  have hy_not_sp_b : γ_in[i + idx]'hidx_b_lt ∉ u.reverse := hIw_not_sp _ hy_in_Iw
  have hy_not_sp_w : γ_w[idx]'hidx2 ∉ [r_w] := by
    obtain ⟨_, hout⟩ := commonPrefixLen_ipath G hspec_w.tree hspec_w.sp_path hγ_w
    exact hout idx (by rw [← hrwdef, hcp_w]; exact hidx_pos) hidx2
  obtain ⟨_, ha_b, _⟩ := anchorDepth_spec G hd hspec_b hγ_in hidx_b_lt hy_not_sp_b
  obtain ⟨_, ha_w, _⟩ := anchorDepth_spec G hd hspec_w hγ_w hidx2 hy_not_sp_w
  rw [hγw_el, hγw_prev] at ha_w
  -- Show `anchorDepth G hspec_w y = anchorDepth G hspec_b y` via `regAnchor_D_eq_of_sub`!
  have hD_eq : anchorDepth G hspec_w (γ_in[i + idx]'hidx_b_lt) =
      anchorDepth G hspec_b (γ_in[i + idx]'hidx_b_lt) := by
    refine regAnchor_D_eq_of_sub G hd hIw_sub ha_w ha_b fun q hq z hz hzin => ?_
    -- Extract the shell-boundary contradiction in `bInt k = retInt k ∪ F_k`!
    -- Since `γ_in[i + idx] ∈ I_w`, write `γ_w` as a path in `fwdSet G p_w r_w (T_k - i)` to see `D_w = T_k - (i + idx)`!
    -- Even simpler: `ha_w` comes from `Iw_spec`, whose `RegAnchor` carries `p_anc, v_anc, T_anc, d_y, Inc, hchk, q_y`!
    -- Wait: `ha_w` has `d_y + D_w = T_anc`, and in `Iw_spec`, `p_anc = p_k, v_anc = r_b, T_anc = T_k, Inc = insert a₀ (retInt k), hchk = hfwd_k`!
    -- Better: compute `D_w = T_k - i - idx` directly by constructing `RegAnchor G d O R I_w (γ_w[idx]) (γ_w[idx-1]) (T_k - i - idx)`!
    -- Actually, we can prove `z ∉ bInt k` directly from `fwdSet_subtree_iff` using `q_w` + `γ_w.take (idx + 1)`!
    -- Wait: `p_w :: γ_w.take (idx + 1) ∈ fwdPaths G p_w r_w idx`!
    have hγw_tk : γ_w.take (idx + 1) ∈ ipath G I_w r_w :=
      prefix_mem_ipath G hγ_w (List.take_prefix _ _)
        (by intro h; have := congrArg List.length h; simp [Nat.min_eq_left (by omega : idx + 1 ≤ γ_w.length)] at this)
    -- `p_w :: γ_w.take (idx + 1)` is a simple path of length `idx + 2` in `fwdPaths G p_w r_w idx`!
    -- Concatenate with `q_w` to get a path `q_y ∈ fwdPaths G p_k r_b (i + idx)` with `q_w <+: q_y` and `i + idx < T_k`!
    have hqy_ex : i + idx < T_k ∧ ∃ q_y ∈ SCLarge.fwdPaths G p_k r_b (i + idx),
        q_w <+: q_y ∧ q_y.getLastD p_k = γ_in[i + idx]'hidx_b_lt ∧
        q_y.getD (i + idx) p_k = γ_in[i + idx - 1]'(by omega) := by
      suffices ∀ j (hj : j < γ_w.length),
          i + j < T_k ∧ ∃ q_j ∈ SCLarge.fwdPaths G p_k r_b (i + j),
            q_w <+: q_j ∧ q_j.getLastD p_k = γ_w[j]'hj ∧
            q_j.getD (i + j) p_k = if j = 0 then p_w else γ_w[j - 1]'(by omega) by
        obtain ⟨hlt, q_y, hqy, hpref, hl, hp⟩ := this idx hidx2
        rw [if_neg (by omega), hγw_prev] at hp
        rw [hγw_el] at hl
        exact ⟨hlt, q_y, hqy, hpref, hl, hp⟩
      intro j
      induction j with
      | zero =>
        intro hj
        have h0 : γ_w[0]'hj = r_w := by
          have hh := ((mem_ipath G).1 hγ_w).1.1
          rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hj] at hh; exact Option.some.inj hh
        exact ⟨by omega, q_w, hqw_mem, List.prefix_refl q_w, by rw [hqw_last, h0],
          by rw [Nat.add_zero, if_pos rfl]; exact hqw_prev⟩
      | succ j ih =>
        intro hj
        obtain ⟨hj_lt_T, q_j, hqj, hpref_j, hl_j, hp_j⟩ := ih (by omega)
        have hch_w := ((mem_ipath G).1 hγ_w).1.2.2
        have hnd_w := ((mem_ipath G).1 hγ_w).1.2.1
        have hadj_j : G.Adj (γ_w[j]'(by omega)) (γ_w[j + 1]'hj) :=
          List.isChain_iff_getElem.1 hch_w j hj
        have hne_prev : γ_w[j + 1]'hj ≠ q_j.getD (i + j) p_k := by
          rw [hp_j]; split_ifs with hj0
          · subst hj0
            intro heq
            have hpw_not : p_w ∉ I_w := by
              intro hmem
              have h1 := (fwdSet_subtree_iff G hfwd_k hpk_inc hqw_mem (by omega) hbnd.2.2.2).1
                (by rw [hqw_prev, hqw_last]; exact hmem)
              obtain ⟨j2, hj2, q2, hq2, hpref2, hq2last⟩ := h1
              obtain ⟨hdl, hdl_last⟩ := fwdPath_dropLast G (r := i - 1) (by simpa [Nat.sub_add_cancel hi1] using hqw_mem)
              rw [Nat.sub_add_cancel hi1] at hdl_last
              have heq2 := hfwd_k.2.1 (i - 1) (by omega) j2 (by omega) q_w.dropLast hdl q2 hq2
                (hdl_last.trans (hqw_prev.trans hq2last.symm))
              have hlen1 := (fwdPaths_props G hdl).2.2.2.1
              have hlen2 := hpref2.length_le
              have hlen_qw := (fwdPaths_props G hqw_mem).2.2.2.1
              rw [← heq2, hlen1, hlen_qw] at hlen2; omega
            exact hpw_not (heq ▸ ((mem_ipath G).1 hγ_w).2 _ (List.getElem_mem hj))
          · intro heq
            have hinj := (List.nodup_iff_injective_getElem.1 hnd_w)
              (a₁ := ⟨j + 1, hj⟩) (a₂ := ⟨j - 1, by omega⟩) heq
            have : j + 1 = j - 1 := congrArg Fin.val hinj; omega
        have hzkids : γ_w[j + 1]'hj ∈ kidsF G (q_j.getD (i + j) p_k) (q_j.getLastD p_k) :=
          mem_erase.2 ⟨hne_prev, (SimpleGraph.mem_neighborFinset G _ _).2 (hl_j.symm ▸ hadj_j)⟩
        have hext : q_j ++ [γ_w[j + 1]'hj] ∈ SCLarge.fwdPaths G p_k r_b (i + (j + 1)) := by
          simpa [Nat.add_assoc] using fwdPath_extend G hfwd_k hpk_inc hqj (by omega) hzkids
        have hyj1_Iw : γ_w[j + 1]'hj ∈ I_w := ((mem_ipath G).1 hγ_w).2 _ (List.getElem_mem hj)
        have h1 := (fwdSet_subtree_iff G hfwd_k hpk_inc hqw_mem (by omega) hbnd.2.2.2).1
          (by rw [hqw_prev, hqw_last]; exact hyj1_Iw)
        obtain ⟨j2, hj2, q2, hq2, _, hq2last⟩ := h1
        have heq2 := hfwd_k.2.1 (i + (j + 1)) (by omega) j2 (by omega) _ hext q2 hq2 (by simpa using hq2last.symm)
        have hlt2 : i + (j + 1) < T_k := by
          have := congrArg List.length heq2
          rw [(fwdPaths_props G hext).2.2.2.1, (fwdPaths_props G hq2).2.2.2.1] at this; omega
        refine ⟨hlt2, q_j ++ [γ_w[j + 1]'hj], hext, hpref_j.trans (List.prefix_append _ _), by simp, ?_⟩
        rw [if_neg (by omega)]
        have hlen_qj := (fwdPaths_props G hqj).2.2.2.1
        rw [List.getD_eq_getElem _ _ (by simp [hlen_qj]; omega),
          List.getElem_append_left (by omega : i + (j + 1) < q_j.length)]
        have hidx_e : i + (j + 1) = i + j + 1 := by omega
        simp only [hidx_e, Nat.add_sub_cancel]
        rw [← getLastD_eq_getElem_of_len (q := q_j) (n := i + j + 1) p_k (by omega), hl_j]
    obtain ⟨hiidx_lt, q_y, hqy, hqw_pref_qy, hqy_last, hqy_prev⟩ := hqy_ex
    -- Show `i + idx + anchorDepth G hspec_w (γ_in[i + idx]) = T_k`!
    set D_w := anchorDepth G hspec_w (γ_in[i + idx]'hidx_b_lt) with hDwdef
    have hDw_sum : i + idx + D_w = T_k := by
      have hDw1 : 1 ≤ D_w := ha_w.1
      have hge : T_k ≤ i + idx + D_w := by
        by_contra hlt
        have hcat0 := fwdPaths_concat G hfwd_k hpk_inc hqy (j := D_w - 1) (by omega)
          (by rw [hqy_prev, hqy_last]; exact hq)
        have hzkids0 : z ∈ kidsF G ((q_y.dropLast ++ q.tail).getD (i + idx + (D_w - 1)) p_k)
            ((q_y.dropLast ++ q.tail).getLastD p_k) := by
          rw [hcat0.2.2, hcat0.2.1, hqy_prev]; exact hz
        have hext0 := fwdPath_extend G hfwd_k hpk_inc hcat0.1 (by omega) hzkids0
        have hqw_pref_cat : q_w <+: q_y.dropLast ++ q.tail ++ [z] := by
          have hqy_ne : q_y ≠ [] := by have := (fwdPaths_props G hqy).2.2.2.1; intro h; rw [h] at this; simp at this
          have hqy_eq : q_y.dropLast ++ [q_y.getLastD p_k] = q_y := by
            have : q_y.getLastD p_k = q_y.getLast hqy_ne := by
              rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hqy_ne]; rfl
            rw [this, List.dropLast_append_getLast hqy_ne]
          have hq1 := (fwdPaths_props G hq).2.2.2.2.1
          have hqlen := (fwdPaths_props G hq).2.2.2.1
          have hqt_hd : q.tail.head? = some (q_y.getLastD p_k) := by
            cases q with | nil => simp at hqlen | cons a t => cases t with | nil => simp at hqlen | cons b t' =>
              simp only [List.tail_cons, List.head?_cons]; rw [hqy_last]; exact hq1
          cases hqt : q.tail with
          | nil => rw [hqt] at hqt_hd; simp at hqt_hd
          | cons b t' =>
            rw [hqt] at hqt_hd; have hb := Option.some.inj hqt_hd; subst hb
            have hqy_pref : q_y <+: q_y.dropLast ++ (q_y.getLastD p_k :: t') :=
              ⟨t', by rw [← hqy_eq]; simp⟩
            exact hqw_pref_qy.trans (hqy_pref.trans (List.prefix_append _ _))
        have hz_in_Iw : z ∈ I_w := by
          rw [hIwdef, ← hqw_prev, ← hqw_last, fwdSet_subtree_iff G hfwd_k hpk_inc hqw_mem (by omega) hbnd.2.2.2]
          exact ⟨i + idx + (D_w - 1) + 1, by omega, _, hext0, hqw_pref_cat, by simp⟩
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hsh_w⟩ := id ha_w
        exact hsh_w q hq z hz hz_in_Iw
      have hle : i + idx + D_w ≤ T_k := by
        by_contra hgt
        obtain ⟨q', hq', ⟨z', hz'⟩⟩ := regAnchor_exists_fwdPath G hd ha_w (T_k - (i + idx) - 1) (by omega)
        have hadj_z' : G.Adj (q'.getLastD (γ_in[i + idx - 1]'(by omega))) z' :=
          (SimpleGraph.mem_neighborFinset G _ _).1 (mem_erase.1 hz').2
        obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hint_w, _⟩ := id ha_w
        have hz'_Iw : z' ∈ I_w := hint_w (T_k - (i + idx) - 1) (by omega) q' hq' z' hadj_z'
        have hcat' := fwdPaths_concat G hfwd_k hpk_inc hqy (j := T_k - (i + idx) - 1) (by omega)
          (by rw [hqy_prev, hqy_last]; exact hq')
        have hzkids' : z' ∈ kidsF G ((q_y.dropLast ++ q'.tail).getD (i + idx + (T_k - (i + idx) - 1)) p_k)
            ((q_y.dropLast ++ q'.tail).getLastD p_k) := by
          rw [hcat'.2.2, hcat'.2.1, hqy_prev]; exact hz'
        have hext' := fwdPath_extend G hfwd_k hpk_inc hcat'.1 (by omega) hzkids'
        have hlen' : i + idx + (T_k - (i + idx) - 1) + 1 = T_k := by omega
        rw [hlen'] at hext'
        have h1 := (fwdSet_subtree_iff G hfwd_k hpk_inc hqw_mem (by omega) hbnd.2.2.2).1
          (by rw [hqw_prev, hqw_last]; exact hz'_Iw)
        obtain ⟨j2, hj2, q2, hq2, _, hq2last⟩ := h1
        have heq2 := hfwd_k.2.1 T_k hbnd.2.2.2 j2 (by omega) _ hext' q2 hq2 (by simpa using hq2last.symm)
        have := congrArg List.length heq2
        rw [(fwdPaths_props G hext').2.2.2.1, (fwdPaths_props G hq2).2.2.2.1] at this; omega
      omega
    -- With `i + idx + D_w = T_k`: `q_cat := q_y.dropLast ++ q.tail ++ [z]` is in `fwdPaths G p_k r_b T_k`!
    -- By `hfwd_k.2.2 T_k`, `z ∉ retInt k`; by `hfwd_k.2.1`, `z ∉ F_k`! Contradicts `hzin : z ∈ bInt k`!
    have hcat := fwdPaths_concat G hfwd_k hpk_inc hqy (j := D_w - 1)
      (by omega) (by rw [hqy_prev, hqy_last]; exact hq)
    have hzkids : z ∈ kidsF G ((q_y.dropLast ++ q.tail).getD (i + idx + (D_w - 1)) p_k)
        ((q_y.dropLast ++ q.tail).getLastD p_k) := by
      rw [hcat.2.2, hcat.2.1, hqy_prev]; exact hz
    have hext := fwdPath_extend G hfwd_k hpk_inc hcat.1 (by omega) hzkids
    have hlen_ext : i + idx + (D_w - 1) + 1 = T_k := by
      have := ha_w.1; omega
    rw [hlen_ext] at hext
    rcases mem_union.1 hzin with hret | hF
    · have hnot := (hfwd_k.2.2 T_k (by omega) hbnd.2.2.2 _ hext).2.1
      rw [getLastD_append_singleton] at hnot
      exact hnot (mem_insert_of_mem hret)
    · unfold fwdSet at hF; rw [mem_biUnion] at hF
      obtain ⟨j', hj'T, hzj'⟩ := hF; rw [mem_range] at hj'T; rw [mem_image] at hzj'
      obtain ⟨q2, hq2, hq2last⟩ := hzj'
      have heq := hfwd_k.2.1 T_k hbnd.2.2.2 j' (by omega) _ hext q2 hq2 (by simpa using hq2last.symm)
      have := congrArg List.length heq
      rw [(fwdPaths_props G hext).2.2.2.1, (fwdPaths_props G hq2).2.2.2.1] at this; omega
  -- Finally, `commonPrefixLen u.reverse γ_in ≤ i + idx` (because `γ_in[i + idx] ∉ u.reverse`!),
  -- and `γ_in.length - 1 - (i + idx) = γ_w.length - 1 - idx`!
  have hcp_b_le : commonPrefixLen u.reverse γ_in ≤ i + idx := by
    by_contra hgt
    push Not at hgt
    have heq_cp : ∀ n : ℕ, ∀ l₁ l₂ : List V, n < commonPrefixLen l₁ l₂ →
        ∃ (h1 : n < l₁.length) (h2 : n < l₂.length), l₁[n]'h1 = l₂[n]'h2 := by
      intro n
      induction n with
      | zero =>
        intro l₁ l₂ h
        cases l₁ with | nil => simp [commonPrefixLen] at h | cons a xs =>
          cases l₂ with | nil => simp [commonPrefixLen] at h | cons b ys =>
            simp only [commonPrefixLen] at h; split_ifs at h with hab
            · exact ⟨by simp, by simp, hab⟩
            · omega
      | succ n ih =>
        intro l₁ l₂ h
        cases l₁ with | nil => simp [commonPrefixLen] at h | cons a xs =>
          cases l₂ with | nil => simp [commonPrefixLen] at h | cons b ys =>
            simp only [commonPrefixLen] at h; split_ifs at h with hab
            · obtain ⟨h1, h2, heq⟩ := ih xs ys (by omega)
              exact ⟨by simp; omega, by simp; omega, by simpa using heq⟩
            · omega
    obtain ⟨h1, _, heq⟩ := heq_cp (i + idx) u.reverse γ_in hgt
    exact hy_not_sp_b (heq ▸ List.getElem_mem h1)
  have hcp1_b := (commonPrefixLen_ipath G hspec_b.tree hspec_b.sp_path hγ_in).1
  have hlen_sub : γ_in.length - 1 - (i + idx) = γ_w.length - 1 - idx := by
    rw [hγw_eq, List.length_drop]; omega
  rw [hγw_el, hγw_prev] at hc_v
  rw [hγw_el]
  rw [hγw_el, hD_eq] at hm2
  rw [← hlen_sub] at hm1
  exact mem_specTstList_of G sl hspec_b (by omega) hidx_b_lt hc_v hm1 hm2

end finalAsm

end CoefD5Aux

open CoefD5Aux in
/-- **[COEF-D5]** (`N.coef_d5`, `overlap.md:88–97`). -/
theorem N.coef_d5_proof {d : ℕ} (hd : 2 ≤ d) (hP4 : SCCutsPre.P4Stmt d)
    (hP6 : SCCutsPre.P6Stmt d) (hP7 : SCCutsPre.P7Stmt d) : CoefD5Stmt d := by
  intro lamLo hlo
  obtain ⟨C_θ, hCθ0, hblock⟩ := sum_thetaInf_block hd
  refine ⟨C_θ, hCθ0, fun Cb hCb => ⟨1, one_pos, fun c0 hc0 hc01 K h₀ C_h2 K_h2 hCh2 hKh2 => ?_⟩⟩
  set M_b : ℝ := 10 * (K : ℝ) / c0 + 3 with hMbdef
  have hMb0 : 0 ≤ M_b := by positivity
  obtain ⟨R1_b, hR1b_4, hRS_b⟩ := batchTreeSpec_rough_and_shell hd hMb0 h₀ hCh2 hKh2
  obtain ⟨R1_3, hR13_4, hRS_3⟩ := batchTreeSpec_rough_and_shell hd (M := 3) (by norm_num) h₀ hCh2 hKh2
  refine ⟨max R1_b R1_3, fun R0 hR0 => ?_⟩
  have hC7_0 : 0 ≤ Classical.choose hP7 := (Classical.choose_spec hP7).1
  refine ⟨3, 1 / 6, 1, 2 * Classical.choose hP7, 1, by norm_num, by norm_num, by linarith, le_rfl,
    fun ζ ε hζ hε => ?_⟩
  obtain ⟨C_b, hCb0, hspec_b_rs⟩ := hRS_b ζ ε hζ hε
  obtain ⟨C_3, hC30, hspec_3_rs⟩ := hRS_3 ζ ε hζ hε
  refine ⟨max (2 * (d : ℝ)) (max C_b C_3), 1, by positivity,
    fun V _ _ G _ hdeg sl lam O W a₀ x hRow hR0_le θ hθ => ?_⟩
  set R := SCBatches.Rsc G d c0 W x with hRdef
  have hR_b : R1_b ≤ R := (le_max_left _ _).trans (hR0.trans hR0_le)
  have hR_3 : R1_3 ≤ R := (le_max_right _ _).trans (hR0.trans hR0_le)
  have hR4 : 4 ≤ R := le_trans hR1b_4 hR_b
  have hR_rx : R ≤ SCCutsPre.rx G d W x + 1 := Rsc_le_rx_add_one G hd hdeg hc0 hc01 hRow.W_nn x
  have hlam0 : ∀ v, 0 ≤ lam v := fun v => by
    rcases hRow.lam_ok v with h0 | ⟨h1, _⟩
    · exact h0 ▸ le_rfl
    · linarith
  have hC_ge_2d : 2 * (d : ℝ) ≤ max (2 * (d : ℝ)) (max C_b C_3) := le_max_left _ _
  have hC_ge_b : C_b ≤ max (2 * (d : ℝ)) (max C_b C_3) := (le_max_left _ _).trans (le_max_right _ _)
  have hC_ge_3 : C_3 ≤ max (2 * (d : ℝ)) (max C_b C_3) := (le_max_right _ _).trans (le_max_right _ _)
  have hdpos : (0 : ℝ) < d := by positivity
  constructor
  · -- **(1) Live batch trees `bInt` and their descendant `(J11)` forward subtrees `I_w`:**
    intro k hk u hu hlive γ_in hγ_in
    set hspec_b := bInt_spec G hc0 (by omega) hRow hθ hk hu hlive
    set tl := specTstList G sl hspec_b γ_in with htldef
    obtain ⟨htl_ok, htl_cnt⟩ := specTstList_ok_and_count G hd hdeg hP6 hP7 sl hlo hRow.lam_ok hRow.crit
      hspec_b (by omega) hγ_in
    refine ⟨tl, ?_, ?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨h1, h2, h3⟩ := htl_ok t ht
      refine ⟨h1, ?_, h3⟩
      have h2' : (t.sc : ℝ) ≤ 3 * (R : ℝ) := by exact_mod_cast h2
      have hR' : (R : ℝ) ≤ (SCCutsPre.rx G d W x : ℝ) + 1 := by exact_mod_cast hR_rx
      linarith
    · intro s
      have hc := htl_cnt s
      rw [pow_one]
      have h1 : (0 : ℝ) ≤ 1 + (s : ℝ) := by positivity
      calc (((tl.filter (fun t => t.sc = s)).length : ℕ) : ℝ)
          ≤ (2 * (d : ℝ)) * (1 + (s : ℝ)) := by simpa using hc
        _ ≤ max (2 * (d : ℝ)) (max C_b C_3) * (1 + (s : ℝ)) := by gcongr
    · -- **(1a) `bInt` (with 1-step shift `v0.length ≤ 1`):**
      intro σ hσ v0 hv0
      dsimp only
      intro z hzS hzlab
      have hbf0 : 0 ≤ bfac ε (SCProb.hcMu G lam) tl σ :=
        le_trans zero_le_one (bfac_ge_one_and_mem hd ε (SCProb.hcMu G lam) tl σ).1
      refine ⟨fun l hzl a ha s hs => ?_, fun L hL l hzl a ha hzTp => ?_⟩
      · obtain ⟨hr, hsh⟩ := hspec_b_rs V G hdeg hR_b sl hlo hlam0 hRow.crit hspec_b hγ_in tl
          (fun idx h1 h2 c_v hc_v m hm1 hm2 => mem_specTstList_of G sl hspec_b h1 h2 hc_v hm1 hm2)
          σ hσ v0 hv0 z hzS hzlab l hzl a ha s hs
        exact ⟨hr.trans (mul_le_mul_of_nonneg_right hC_ge_b (Real.rpow_pos_of_pos hdpos _).le),
          hsh.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC_ge_b (Real.rpow_pos_of_pos hdpos _).le) hbf0)⟩
      · exact hblock V G hR4 sl hRow.crit hlo hspec_b σ v0 hL z hzS hzl ha hzTp
    · -- **(1b) `(J11)` descendant forward subtrees `I_w`:**
      intro i hi w hw
      dsimp only
      intro hmem_Iw σ hσ z hzS hzlab
      set hspec_w := Iw_spec G hc0 (by omega) hRow hθ hk hu hlive hi hw
      obtain ⟨γ_w, hγ_w, hγw_last⟩ := hspec_w.tree.conn _ hmem_Iw
      have hcp_w : commonPrefixLen [SCBatches.vtx x w ((SCBatches.batAt R θ k).start + i)] γ_w - 1 = 0 := by
        have hh := ((mem_ipath G).1 hγ_w).1.1
        cases γ_w with | nil => simp at hh | cons a t =>
          simp only [List.head?_cons, Option.some.injEq] at hh; simp [commonPrefixLen, hh]
      have hbf0 : 0 ≤ bfac ε (SCProb.hcMu G lam) tl σ :=
        le_trans zero_le_one (bfac_ge_one_and_mem hd ε (SCProb.hcMu G lam) tl σ).1
      have hnil_Iocc : ∀ (I' : Finset V) (r' : V),
          ((SCBatches.occW G d sl lam I' r' σ).filter (fun γ => ([] : SCBatches.Wd d) <+: γ)).image
            (fun γ => γ.drop ([] : SCBatches.Wd d).length) = SCBatches.occW G d sl lam I' r' σ :=
        fun _ _ => by simp
      refine ⟨fun l hzl a ha s hs => ?_, fun L hL l hzl a ha hzTp => ?_⟩
      · have hres := hspec_3_rs V G hdeg hR_3 sl hlo hlam0 hRow.crit hspec_w hγ_w tl
          (fun idx h1 h2 c_v hc_v m hm1 hm2 =>
            Iw_tests_in_bInt_specTstList G hd sl hc0 (by omega) hRow hθ hk hu hlive hi hw hγ_in hγ_w
              hγw_last idx h1 h2 c_v hc_v m hm1 hm2)
          σ hσ [] (by simp) z (by simpa [SCHeat.shiftS_nil] using hzS) (by rw [List.nil_append, hγw_last]; exact hzlab)
          l hzl a ha s (by simpa [SCHeat.shiftS_nil, hnil_Iocc] using hs)
        simp only [SCHeat.shiftS_nil, SCHeat.shiftL_nil, hnil_Iocc, hcp_w, zero_add] at hres
        exact ⟨hres.1.trans (mul_le_mul_of_nonneg_right hC_ge_3 (Real.rpow_pos_of_pos hdpos _).le),
          hres.2.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC_ge_3 (Real.rpow_pos_of_pos hdpos _).le) hbf0)⟩
      · have hbl := hblock V G hR4 sl hRow.crit hlo hspec_w σ [] hL z
          (by simpa [SCHeat.shiftS_nil] using hzS) hzl ha
          (by simpa [SCHeat.shiftS_nil, hnil_Iocc] using hzTp)
        simpa [SCHeat.shiftS_nil, SCHeat.shiftL_nil, hnil_Iocc] using hbl
  · -- **(2) Live final forward ball `finInt`:**
    intro u hu _ hfin γ_in hγ_in
    set hspec_f := finInt_spec G hc0 (by omega) hRow hθ hu hfin
    set tl := specTstList G sl hspec_f γ_in with htldef
    obtain ⟨htl_ok, htl_cnt⟩ := specTstList_ok_and_count G hd hdeg hP6 hP7 sl hlo hRow.lam_ok hRow.crit
      hspec_f (by omega) hγ_in
    have hcp_f : commonPrefixLen [SCBatches.vtx x u (SCBatches.totLen θ)] γ_in - 1 = 0 := by
      have hh := ((mem_ipath G).1 hγ_in).1.1
      cases γ_in with | nil => simp at hh | cons a t =>
        simp only [List.head?_cons, Option.some.injEq] at hh; simp [commonPrefixLen, hh]
    refine ⟨tl, ?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨h1, h2, h3⟩ := htl_ok t ht
      refine ⟨h1, ?_, h3⟩
      have h2' : (t.sc : ℝ) ≤ 3 * (R : ℝ) := by exact_mod_cast h2
      have hR' : (R : ℝ) ≤ (SCCutsPre.rx G d W x : ℝ) + 1 := by exact_mod_cast hR_rx
      linarith
    · intro s
      have hc := htl_cnt s
      rw [pow_one]
      have h1 : (0 : ℝ) ≤ 1 + (s : ℝ) := by positivity
      calc (((tl.filter (fun t => t.sc = s)).length : ℕ) : ℝ)
          ≤ (2 * (d : ℝ)) * (1 + (s : ℝ)) := by simpa using hc
        _ ≤ max (2 * (d : ℝ)) (max C_b C_3) * (1 + (s : ℝ)) := by gcongr
    · intro σ hσ
      dsimp only
      intro z hzS hzlab
      have hbf0 : 0 ≤ bfac ε (SCProb.hcMu G lam) tl σ :=
        le_trans zero_le_one (bfac_ge_one_and_mem hd ε (SCProb.hcMu G lam) tl σ).1
      have hnil_Iocc : ∀ (I' : Finset V) (r' : V),
          ((SCBatches.occW G d sl lam I' r' σ).filter (fun γ => ([] : SCBatches.Wd d) <+: γ)).image
            (fun γ => γ.drop ([] : SCBatches.Wd d).length) = SCBatches.occW G d sl lam I' r' σ :=
        fun _ _ => by simp
      refine ⟨fun l hzl a ha s hs => ?_, fun L hL l hzl a ha hzTp => ?_⟩
      · have hres := hspec_3_rs V G hdeg hR_3 sl hlo hlam0 hRow.crit hspec_f hγ_in tl
          (fun idx h1 h2 c_v hc_v m hm1 hm2 => mem_specTstList_of G sl hspec_f h1 h2 hc_v hm1 hm2)
          σ hσ [] (by simp) z (by simpa [SCHeat.shiftS_nil] using hzS) (by rw [List.nil_append]; exact hzlab)
          l hzl a ha s (by simpa [SCHeat.shiftS_nil, hnil_Iocc] using hs)
        simp only [SCHeat.shiftS_nil, SCHeat.shiftL_nil, hnil_Iocc, hcp_f, zero_add] at hres
        exact ⟨hres.1.trans (mul_le_mul_of_nonneg_right hC_ge_3 (Real.rpow_pos_of_pos hdpos _).le),
          hres.2.trans (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC_ge_3 (Real.rpow_pos_of_pos hdpos _).le) hbf0)⟩
      · have hbl := hblock V G hR4 sl hRow.crit hlo hspec_f σ [] hL z
          (by simpa [SCHeat.shiftS_nil] using hzS) hzl ha
          (by simpa [SCHeat.shiftS_nil, hnil_Iocc] using hzTp)
        simpa [SCHeat.shiftS_nil, SCHeat.shiftL_nil, hnil_Iocc] using hbl

end CritFPTAS.SCOverlap
