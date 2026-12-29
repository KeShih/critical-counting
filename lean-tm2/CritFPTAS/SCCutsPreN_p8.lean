import CritFPTAS.SCCutsPreStmts
import CritFPTAS.SCCutsPreN_p1_profile
import CritFPTAS.SCCutsPreN_p11_r_le_n
import CritFPTAS.SCHeatFinal
import CritFPTAS.snprobFinal

/-!
# CUTS-PRE node [P8] `p8`: proof of `P8Stmt` (cuts.md:80–84)

Proves `theorem CritFPTAS.SCCutsPre.N.p8_proof` with the verbatim frozen signature of `N.p8`
(`SCCutsPreNodes.lean:152`), from `P7Stmt`, `P4Stmt`, `P6Stmt`, and `CutMarkovStmt`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Finset

namespace CritFPTAS.SCCutsPre.N.p8_aux

open CritFPTAS CritFPTAS.SCCutsPre

/-! ### Elementary positivity and boundedness lemmas -/

lemma V0c_pos {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1) (x : V) :
    0 < V0c G d x := by
  have hcard : (0 : ℝ) < (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨x⟩
  have hg : ∀ y, 0 ≤ SCPos0.posE G d y + (Fintype.card V : ℝ)⁻¹ + cutCharge G d y := fun y =>
    add_nonneg (add_nonneg (SCPos0.posE_nonneg G d y) (by positivity))
      (N.cutCharge_nonneg hd G hdeg y)
  have hgx : 0 < SCPos0.posE G d x + (Fintype.card V : ℝ)⁻¹ + cutCharge G d x := by
    have h1 := SCPos0.posE_nonneg G d x
    have h2 : (0 : ℝ) < (Fintype.card V : ℝ)⁻¹ := inv_pos.mpr hcard
    have h3 := N.cutCharge_nonneg hd G hdeg x
    linarith
  have hsop : 0 < SCTransport.Sop G d
      (fun y => SCPos0.posE G d y + (Fintype.card V : ℝ)⁻¹ + cutCharge G d y) x :=
    lt_of_lt_of_le hgx (N.self_le_sop G d hg x)
  unfold V0c SCTransport.V0
  exact lt_min zero_lt_one hsop

lemma abs_condE_le {V : Type*} [Fintype V] [DecidableEq V] {μ : (V → Bool) → ℝ}
    (hμ : ∀ σ, 0 ≤ μ σ) (B : Finset V) {f : (V → Bool) → ℝ} {M : ℝ}
    (hf : ∀ τ, |f τ| ≤ M) (σ : V → Bool) : |condE μ B f σ| ≤ M := by
  have hM : 0 ≤ M := (abs_nonneg _).trans (hf σ)
  unfold condE
  set N := ∑ τ, if (∀ z ∈ B, τ z = σ z) then μ τ * f τ else 0
  set D := ∑ τ, if (∀ z ∈ B, τ z = σ z) then μ τ else 0
  have hD : 0 ≤ D := Finset.sum_nonneg fun τ _ => by split_ifs <;> simp [hμ τ]
  have hN : |N| ≤ M * D := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun τ _ => ?_
    split_ifs
    · rw [abs_mul, abs_of_nonneg (hμ τ), mul_comm M]
      exact mul_le_mul_of_nonneg_left (hf τ) (hμ τ)
    · simp
  rcases hD.lt_or_eq with hDp | hD0
  · rw [abs_div, abs_of_pos hDp, div_le_iff₀ hDp]; exact hN
  · rw [← hD0, div_zero, abs_zero]; exact hM

lemma sRow_mem {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a x : V} (hax : G.Adj a x) :
    0 ≤ sRow (muC G d) a x ∧ sRow (muC G d) a x ≤ 1 := by
  set μ := muC G d
  have hμ : ∀ σ, 0 ≤ μ σ := (SCProb.hcMu_prob G (fun _ => lamc d) (fun _ => (lamc_pos hd).le)).1
  have hμ1 : ∑ σ, μ σ = 1 := (SCProb.hcMu_prob G (fun _ => lamc d) (fun _ => (lamc_pos hd).le)).2
  have hocc0 : ∀ (z : V) τ, 0 ≤ occB z τ := fun z τ => by unfold occB; split_ifs <;> norm_num
  have hocc1 : ∀ (z : V) τ, occB z τ ≤ 1 := fun z τ => by unfold occB; split_ifs <;> norm_num
  have hle : Ex μ (occB x) ≤ 1 - Ex μ (occB a) := by
    unfold Ex
    rw [← hμ1, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun τ _ => ?_
    rcases (hμ τ).lt_or_eq with hp | h0
    · have hI : IsIndep G (SCProb.occSet τ) :=
        (SCProb.hcMu_pos_iff G (fun _ => lamc d) (fun _ => lamc_pos hd) τ).1 hp
      have hnb : ¬ (τ a = true ∧ τ x = true) := by
        rintro ⟨ha, hx⟩
        exact hI a (by simp [SCProb.occSet, ha]) x (by simp [SCProb.occSet, hx]) hax
      have hox : occB x τ ≤ 1 - occB a τ := by
        unfold occB
        by_cases ha : τ a = true <;> by_cases hx : τ x = true <;> simp_all
      nlinarith [hμ τ]
    · rw [← h0]; simp
  have hτ0 : 0 < μ (fun _ => false) := by
    change 0 < SCProb.hcMu G (fun _ => lamc d) (fun _ => false)
    rw [SCProb.hcMu_pos_iff G (fun _ => lamc d) (fun _ => lamc_pos hd)]
    intro u hu
    simp [SCProb.occSet] at hu
  have hlt : Ex μ (occB a) < 1 := by
    unfold Ex
    rw [← hμ1]
    refine Finset.sum_lt_sum (fun τ _ => by nlinarith [hμ τ, hocc1 a τ])
      ⟨fun _ => false, Finset.mem_univ _, ?_⟩
    simpa [occB] using hτ0
  have hden : 0 < 1 - Ex μ (occB a) := by linarith
  have hnum : 0 ≤ Ex μ (occB x) := Finset.sum_nonneg fun τ _ => mul_nonneg (hμ τ) (hocc0 x τ)
  unfold sRow
  exact ⟨div_nonneg hnum hden.le, (div_le_one hden).2 hle⟩

lemma abs_Mrow_le_one {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a x : V} (hax : G.Adj a x)
    (T : Cut V d) (σ : V → Bool) : |Mrow (muC G d) a x T σ| ≤ 1 := by
  obtain ⟨hμ, -⟩ := SCProb.hcMu_prob G (fun _ => lamc d) (fun _ => (lamc_pos hd).le)
  obtain ⟨hs0, hs1⟩ := sRow_mem hd G hax
  refine abs_condE_le hμ (bdry d T) (fun τ => ?_) σ
  unfold Yrow occB
  rw [abs_le]
  by_cases ha : τ a = true <;> by_cases hx : τ x = true <;> simp [ha, hx] <;> constructor <;> linarith

/-! ### Bridge between `sRow (muC G d) a x` and `SCClock.hcOcc` -/

lemma sRow_eq_hcOcc {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {a x : V} (hax : G.Adj a x) :
    sRow (muC G d) a x = SCClock.hcOcc G (fun _ => lamc d) (univ.erase a) x := by
  set lam : V → ℝ := fun _ => lamc d
  have hlam0 : ∀ v, 0 ≤ lam v := fun _ => (lamc_pos hd).le
  have hZpos : 0 < SCClock.Zw G lam univ := SCClock.Zw_pos hlam0 univ
  have hZapos : 0 < SCClock.Zw G lam (univ.erase a) := SCClock.Zw_pos hlam0 (univ.erase a)
  have htot : ∑ τ : V → Bool, SCProb.hcWeight G lam τ = SCClock.Zw G lam univ := by
    have h := SCProb.hc_transfer G lam univ (by simp) (fun _ => 1)
    simpa [SCClock.Zw] using h
  have hocc_eq : ∀ (z : V) (τ : V → Bool), occB z τ = SCClock.occ z (SCProb.occSet τ) := by
    intro z τ; unfold occB SCClock.occ SCProb.occSet; simp
  have hEx_x : Ex (muC G d) (occB x) =
      (∑ I ∈ indepSets G univ, (∏ v ∈ I, lam v) * SCClock.occ x I) / SCClock.Zw G lam univ := by
    unfold Ex muC SCProb.hcMu
    rw [htot]
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div]
    congr 1
    have h := SCProb.hc_transfer G lam univ (by simp) (SCClock.occ x)
    rw [← h]
    refine Finset.sum_congr rfl fun τ _ => by rw [hocc_eq x τ]
  have hEx_a : 1 - Ex (muC G d) (occB a) = SCClock.Zw G lam (univ.erase a) / SCClock.Zw G lam univ := by
    unfold Ex muC SCProb.hcMu
    rw [htot]
    simp_rw [div_mul_eq_mul_div]
    rw [← Finset.sum_div, one_sub_div hZpos.ne', ← htot, ← Finset.sum_sub_distrib]
    congr 1
    have h1 : ∑ τ : V → Bool, (SCProb.hcWeight G lam τ - SCProb.hcWeight G lam τ * occB a τ) =
        ∑ τ : V → Bool, SCProb.hcWeight G lam τ * (1 - SCClock.occ a (SCProb.occSet τ)) :=
      Finset.sum_congr rfl fun τ _ => by rw [hocc_eq a τ]; ring
    rw [h1, SCProb.hc_transfer G lam univ (by simp) (fun I => 1 - SCClock.occ a I)]
    unfold SCClock.Zw
    have hfilt : indepSets G (univ.erase a) = (indepSets G univ).filter (fun I => a ∉ I) := by
      ext I
      simp only [Finset.mem_filter, SCClock.mem_indepSets, Finset.subset_univ, true_and]
      constructor
      · rintro ⟨hsub, hI⟩
        exact ⟨hI, fun ha => (Finset.mem_erase.1 (hsub ha)).1 rfl⟩
      · rintro ⟨hI, hna⟩
        exact ⟨fun z hz => Finset.mem_erase.2 ⟨fun h => hna (h ▸ hz), Finset.mem_univ z⟩, hI⟩
    rw [hfilt, Finset.sum_filter]
    refine Finset.sum_congr rfl fun I _ => ?_
    unfold SCClock.occ
    split_ifs <;> ring
  have hnum_eq : ∑ I ∈ indepSets G univ, (∏ v ∈ I, lam v) * SCClock.occ x I =
      ∑ I ∈ indepSets G (univ.erase a), (∏ v ∈ I, lam v) * SCClock.occ x I := by
    have hsub : indepSets G (univ.erase a) ⊆ indepSets G univ := fun I hI =>
      SCClock.mem_indepSets.2 ⟨Finset.subset_univ _, (SCClock.mem_indepSets.1 hI).2⟩
    refine (Finset.sum_subset hsub fun I hIu hIna => ?_).symm
    have hI := (SCClock.mem_indepSets.1 hIu).2
    have haI : a ∈ I := by
      by_contra hna
      apply hIna
      exact SCClock.mem_indepSets.2
        ⟨fun z hz => Finset.mem_erase.2 ⟨fun h => hna (h ▸ hz), Finset.mem_univ z⟩, hI⟩
    have hnx : x ∉ I := fun hx => hI a haI x hx hax
    simp [SCClock.occ, hnx]
  unfold sRow SCClock.hcOcc SCClock.hcE
  rw [hEx_x, hEx_a, hnum_eq, div_div_div_cancel_right₀ hZpos.ne']

/-! ### Bounding `|s_{ax} - 1/d|` via (P7) and (P6) -/

lemma poly_exp_bound : ∃ B : ℝ, 0 ≤ B ∧ ∀ (d : ℕ), 2 ≤ d → ∀ n : ℕ,
    (1 + ((n + 4 : ℕ) : ℝ)) ^ 6 * ((d : ℝ)⁻¹) ^ n ≤ B / (1 + (n : ℝ)) := by
  set t : ℝ := Real.log 2 / 7 with ht_def
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have ht : 0 < t := by positivity
  refine ⟨32 / t ^ 7, by positivity, fun d hd n => ?_⟩
  have hd2 : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < (d : ℝ) := by linarith
  have hn5 : (0 : ℝ) ≤ (n : ℝ) + 5 := by positivity
  have h1 : t * ((n : ℝ) + 5) ≤ Real.exp (t * ((n : ℝ) + 5)) := by
    have := Real.add_one_le_exp (t * ((n : ℝ) + 5))
    linarith
  have h7 : (t * ((n : ℝ) + 5)) ^ 7 ≤ Real.exp (7 * (t * ((n : ℝ) + 5))) := by
    calc (t * ((n : ℝ) + 5)) ^ 7 ≤ Real.exp (t * ((n : ℝ) + 5)) ^ 7 :=
          pow_le_pow_left₀ (by positivity) h1 7
      _ = Real.exp ((7 : ℕ) * (t * ((n : ℝ) + 5))) := (Real.exp_natCast_mul 7 _).symm
      _ = Real.exp (7 * (t * ((n : ℝ) + 5))) := by norm_cast
  have hexp : Real.exp (7 * (t * ((n : ℝ) + 5))) = 32 * (2 : ℝ) ^ n := by
    have e : 7 * (t * ((n : ℝ) + 5)) = (((n + 5 : ℕ) : ℝ) * Real.log 2) := by
      rw [ht_def]; push_cast; ring
    rw [e, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2), pow_add]
    norm_num
    ring
  rw [hexp, mul_pow] at h7
  have hpow7 : ((n : ℝ) + 5) ^ 7 ≤ (32 / t ^ 7) * (2 : ℝ) ^ n := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (pow_pos ht 7)]
    linarith
  have hdn : (2 : ℝ) ^ n ≤ (d : ℝ) ^ n := pow_le_pow_left₀ (by norm_num) hd2 n
  have hprod : (1 + ((n + 4 : ℕ) : ℝ)) ^ 6 * (1 + (n : ℝ)) ≤ (32 / t ^ 7) * (d : ℝ) ^ n := by
    have e : 1 + ((n + 4 : ℕ) : ℝ) = (n : ℝ) + 5 := by push_cast; ring
    rw [e]
    have hle1 : ((n : ℝ) + 5) ^ 6 * (1 + (n : ℝ)) ≤ ((n : ℝ) + 5) ^ 7 := by
      have : ((n : ℝ) + 5) ^ 7 = ((n : ℝ) + 5) ^ 6 * ((n : ℝ) + 5) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hn5 6)
    exact hle1.trans (hpow7.trans (mul_le_mul_of_nonneg_left hdn (by positivity)))
  rw [inv_pow, mul_inv_le_iff₀ (pow_pos hd0 n), div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  linarith

lemma sRow_near_inv_d {d : ℕ} (hd : 2 ≤ d) (h7 : P7Stmt d) (h6 : P6Stmt d) :
    ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], (∀ v, G.degree v ≤ d + 1) → ∀ (a x : V), G.Adj a x →
      ∀ Vi : ℝ, V0c G d x ≤ Vi → Vi ≤ 1 → 1 ≤ SCTransport.rIdx d Vi →
        |sRow (muC G d) a x - (d : ℝ)⁻¹| ≤ Cs / Real.sqrt (1 + (SCTransport.rIdx d Vi : ℝ)) := by
  obtain ⟨C7, hC7, H7⟩ := h7
  obtain ⟨C6, hC6, H6⟩ := h6
  obtain ⟨B, hB, HB⟩ := poly_exp_bound
  refine ⟨C7 * (Real.sqrt 2 + Real.sqrt (C6 * B * (d : ℝ))), by positivity,
    fun V _ _ G _ hdeg a x hax Vi hV0 hVi1 hn => ?_⟩
  set n := SCTransport.rIdx d Vi with hn_def
  have h7app := H7 V G hdeg (fun _ => lamc d) ∅ (fun _ => ⟨(lamc_pos hd).le, le_rfl⟩)
    (fun _ _ => rfl) a x n hax rfl hn
  rw [← sRow_eq_hcOcc hd G hax] at h7app
  have h6app := (H6 V G hdeg).2.1 a x (n + 4) hax
  have hVipos : 0 < Vi := lt_of_lt_of_le (V0c_pos hd G hdeg x) hV0
  have hVup : Vi ≤ (d : ℝ) * ((d : ℝ)⁻¹) ^ n := N.rIdx_upper hd hVipos hVi1
  have hbp : bPlus G d ∅ a x (n + 4) ≤ C6 * B * (d : ℝ) / (1 + (n : ℝ)) := by
    have hpoly := HB d hd n
    have hV0up : V0c G d x ≤ (d : ℝ) * ((d : ℝ)⁻¹) ^ n := hV0.trans hVup
    calc bPlus G d ∅ a x (n + 4)
        ≤ C6 * (1 + ((n + 4 : ℕ) : ℝ)) ^ 6 * V0c G d x := h6app
      _ ≤ C6 * (1 + ((n + 4 : ℕ) : ℝ)) ^ 6 * ((d : ℝ) * ((d : ℝ)⁻¹) ^ n) :=
          mul_le_mul_of_nonneg_left hV0up (by positivity)
      _ = C6 * (d : ℝ) * ((1 + ((n + 4 : ℕ) : ℝ)) ^ 6 * ((d : ℝ)⁻¹) ^ n) := by ring
      _ ≤ C6 * (d : ℝ) * (B / (1 + (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hpoly (by positivity)
      _ = C6 * B * (d : ℝ) / (1 + (n : ℝ)) := by ring
  have hsq1 : 1 / Real.sqrt (n : ℝ) ≤ Real.sqrt 2 / Real.sqrt (1 + (n : ℝ)) := by
    have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hsn : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by linarith)
    have hsn1 : 0 < Real.sqrt (1 + (n : ℝ)) := Real.sqrt_pos.2 (by linarith)
    rw [div_le_div_iff₀ hsn hsn1, one_mul, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.sqrt_le_sqrt (by linarith)
  have hsq2 : Real.sqrt (bPlus G d ∅ a x (n + 4)) ≤
      Real.sqrt (C6 * B * (d : ℝ)) / Real.sqrt (1 + (n : ℝ)) := by
    rw [← Real.sqrt_div (by positivity : 0 ≤ C6 * B * (d : ℝ))]
    exact Real.sqrt_le_sqrt hbp
  calc |sRow (muC G d) a x - (d : ℝ)⁻¹|
      ≤ C7 * (1 / Real.sqrt (n : ℝ) + Real.sqrt (bPlus G d ∅ a x (n + 4))) := h7app
    _ ≤ C7 * (Real.sqrt 2 / Real.sqrt (1 + (n : ℝ)) +
        Real.sqrt (C6 * B * (d : ℝ)) / Real.sqrt (1 + (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add hsq1 hsq2) hC7
    _ = C7 * (Real.sqrt 2 + Real.sqrt (C6 * B * (d : ℝ))) / Real.sqrt (1 + (n : ℝ)) := by ring

/-! ### Bounds on `SCHeat` marginals and messages -/

lemma marg_bounds {α : Type*} [Fintype α] [DecidableEq α] (S : Finset (List α))
    (lam : List α → ℝ) (hlam : ∀ v ∈ S, 0 ≤ lam v) (v : List α) :
    0 ≤ SCHeat.marg S lam v ∧ SCHeat.marg S lam v ≤ 1 := by
  have hwt0 : ∀ I : SCHeat.Cfg S, 0 ≤ SCHeat.wt S lam I := fun I =>
    Finset.prod_nonneg fun u hu => hlam u ((SCClock.mem_indepSets.1 I.2).1 hu)
  have hZpos : 0 < SCHeat.hcZ S lam := by
    unfold SCHeat.hcZ
    have hmem : (⟨∅, SCClock.empty_mem_indepSets S⟩ : SCHeat.Cfg S) ∈ Finset.univ := Finset.mem_univ _
    have h1 := Finset.single_le_sum (f := fun I : SCHeat.Cfg S => SCHeat.wt S lam I)
      (fun I _ => hwt0 I) hmem
    have he : SCHeat.wt S lam ⟨∅, SCClock.empty_mem_indepSets S⟩ = 1 := by
      simp [SCHeat.wt, SCAn.Poisson.hcWt]
    linarith
  have hind : ∀ J : Finset (List α), 0 ≤ SCHeat.ind v J ∧ SCHeat.ind v J ≤ 1 := fun J => by
    unfold SCHeat.ind; split_ifs <;> norm_num
  unfold SCHeat.marg SCHeat.hcE
  refine ⟨div_nonneg (Finset.sum_nonneg fun I _ => mul_nonneg (hwt0 I) (hind I.1).1) hZpos.le, ?_⟩
  rw [div_le_one hZpos]
  exact Finset.sum_le_sum fun I _ => by nlinarith [hwt0 I, (hind I.1).2]

lemma occMsg_bounds {α : Type*} [Fintype α] [DecidableEq α] (S : Finset (List α))
    (lam : List α → ℝ) (hlam : ∀ v ∈ S, 0 ≤ lam v) (v : List α) :
    0 ≤ SCHeat.occMsg S lam v ∧ SCHeat.occMsg S lam v ≤ 1 :=
  marg_bounds (SCHeat.subtree S v) lam (fun u hu => hlam u (Finset.mem_filter.1 hu).1) v

/-! ### Deep regular structure of a cut with small `leafMass` -/

lemma leafMass_lt_of_adm {d C : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1)
    {x : V} {Vi : ℝ} (hV0 : V0c G d x ≤ Vi) (hVi1 : Vi ≤ 1)
    {T : Cut V d} (hmass : leafMass d none T ≤ (C : ℝ) * Vi)
    {m : ℕ} (hm : 2 * m + C + 2 ≤ SCTransport.rIdx d Vi) :
    leafMass d none T < ((d : ℝ)⁻¹) ^ (2 * m) := by
  set n := SCTransport.rIdx d Vi
  have hd1 : (1 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 1 < d)
  have hd0 : (0 : ℝ) < (d : ℝ) := by linarith
  have hVipos : 0 < Vi := lt_of_lt_of_le (V0c_pos hd G hdeg x) hV0
  have hVup : Vi ≤ (d : ℝ) * ((d : ℝ)⁻¹) ^ n := N.rIdx_upper hd hVipos hVi1
  have hCd : (C : ℝ) * (d : ℝ) < (d : ℝ) ^ (C + 2) := by
    have hnat : C < d ^ (C + 1) := by
      have h1 : C + 1 < 2 ^ (C + 1) := Nat.lt_two_pow_self
      have h2 : 2 ^ (C + 1) ≤ d ^ (C + 1) := Nat.pow_le_pow_left hd (C + 1)
      omega
    have hnatR : (C : ℝ) < (d : ℝ) ^ (C + 1) := by exact_mod_cast hnat
    calc (C : ℝ) * (d : ℝ) < (d : ℝ) ^ (C + 1) * (d : ℝ) := mul_lt_mul_of_pos_right hnatR hd0
      _ = (d : ℝ) ^ (C + 2) := by rw [← pow_succ]
  have hinvpos : 0 < ((d : ℝ)⁻¹) ^ n := by positivity
  have hle : (d : ℝ) ^ (C + 2) * ((d : ℝ)⁻¹) ^ n ≤ ((d : ℝ)⁻¹) ^ (2 * m) := by
    calc (d : ℝ) ^ (C + 2) * ((d : ℝ)⁻¹) ^ n
        = (d : ℝ) ^ (C + 2) * (((d : ℝ)⁻¹) ^ (C + 2) * ((d : ℝ)⁻¹) ^ (n - (C + 2))) := by
            rw [← pow_add, Nat.add_sub_of_le (by omega : C + 2 ≤ n)]
      _ = ((d : ℝ) * (d : ℝ)⁻¹) ^ (C + 2) * ((d : ℝ)⁻¹) ^ (n - (C + 2)) := by
            rw [← mul_assoc, ← mul_pow]
      _ = ((d : ℝ)⁻¹) ^ (n - (C + 2)) := by rw [mul_inv_cancel₀ hd0.ne', one_pow, one_mul]
      _ ≤ ((d : ℝ)⁻¹) ^ (2 * m) :=
            pow_le_pow_of_le_one (inv_nonneg.2 hd0.le) (inv_le_one_of_one_le₀ hd1.le) (by omega)
  calc leafMass d none T ≤ (C : ℝ) * Vi := hmass
    _ ≤ (C : ℝ) * ((d : ℝ) * ((d : ℝ)⁻¹) ^ n) := mul_le_mul_of_nonneg_left hVup (Nat.cast_nonneg C)
    _ = ((C : ℝ) * (d : ℝ)) * ((d : ℝ)⁻¹) ^ n := by ring
    _ < (d : ℝ) ^ (C + 2) * ((d : ℝ)⁻¹) ^ n := mul_lt_mul_of_pos_right hCd hinvpos
    _ ≤ ((d : ℝ)⁻¹) ^ (2 * m) := hle

lemma no_real_leaf_le {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V] [DecidableEq V]
    {T : Cut V d} {m : ℕ} (hmass : leafMass d none T < ((d : ℝ)⁻¹) ^ (2 * m)) :
    ∀ γ ∈ T.P, m < γ.length := by
  intro γ hγ
  by_contra hle
  push Not at hle
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hinv0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := by positivity
  have hinv1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd1
  have h1 : ((d : ℝ)⁻¹) ^ (2 * m) ≤ ((d : ℝ)⁻¹) ^ (2 * γ.length) :=
    pow_le_pow_of_le_one hinv0 hinv1 (by omega)
  have h2 : ((d : ℝ)⁻¹) ^ (2 * γ.length) ≤ ∑ δ ∈ T.P, ((d : ℝ)⁻¹) ^ (2 * δ.length) :=
    Finset.single_le_sum (f := fun δ : List (Fin (d + 1)) => ((d : ℝ)⁻¹) ^ (2 * δ.length))
      (fun _ _ => pow_nonneg hinv0 _) hγ
  have h3 : 0 ≤ ∑ δ ∈ T.S, (missing d none T δ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (δ.length + 1)) :=
    Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hinv0 _)
  unfold leafMass at hmass
  linarith

lemma no_missing_lt {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V] [DecidableEq V]
    {T : Cut V d} {m : ℕ} (hmass : leafMass d none T < ((d : ℝ)⁻¹) ^ (2 * m)) :
    ∀ γ ∈ T.S, γ.length < m → missing d none T γ = 0 := by
  intro γ hγ hlen
  by_contra hpos
  have h1m : (1 : ℝ) ≤ (missing d none T γ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hpos
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (by omega : 1 ≤ d)
  have hinv0 : (0 : ℝ) ≤ (d : ℝ)⁻¹ := by positivity
  have hinv1 : (d : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hd1
  have h1 : ((d : ℝ)⁻¹) ^ (2 * m) ≤ ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1)) :=
    pow_le_pow_of_le_one hinv0 hinv1 (by omega)
  have h2 : ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1)) ≤
      (missing d none T γ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1)) := by
    nlinarith [pow_nonneg hinv0 (2 * (γ.length + 1))]
  have h3 : (missing d none T γ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1)) ≤
      ∑ δ ∈ T.S, (missing d none T δ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (δ.length + 1)) :=
    Finset.single_le_sum
      (f := fun δ : List (Fin (d + 1)) =>
        (missing d none T δ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (δ.length + 1)))
      (fun _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hinv0 _)) hγ
  have h4 : 0 ≤ ∑ δ ∈ T.P, ((d : ℝ)⁻¹) ^ (2 * δ.length) :=
    Finset.sum_nonneg fun _ _ => pow_nonneg hinv0 _
  unfold leafMass at hmass
  linarith

lemma mem_pinS_of_lt {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V} {T : Cut V d}
    (hcut : IsCut G d x none T) {m : ℕ} (hmass : leafMass d none T < ((d : ℝ)⁻¹) ^ (2 * m))
    (σ : V → Bool) {v : List (Fin (d + 1))} (hv : v ∈ T.S) (hlen : v.length < m) :
    v ∈ SCHeat.pinS T.S T.P T.lab σ := by
  unfold SCHeat.pinS
  rw [Finset.mem_filter]
  refine ⟨hv, fun γ hγ hdrop => ?_⟩
  exfalso
  have hne : γ ≠ [] := by
    rintro rfl
    exact Finset.disjoint_left.1 hcut.disj hcut.root_mem hγ
  have hlenγ : γ.length = v.length + 1 := by
    have := List.length_dropLast (xs := γ)
    rw [hdrop] at this
    have hpos : 1 ≤ γ.length := List.length_pos_of_ne_nil hne
    omega
  have hgt := no_real_leaf_le hd hmass γ hγ
  omega

lemma kidCount_le_d_of_ne_nil {d : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1)
    {x : V} {T : Cut V d} (hcut : IsCut G d x none T)
    {v : List (Fin (d + 1))} (hv : v ∈ T.S) (hne : v ≠ []) :
    kidCount d T v ≤ d := by
  set S_ch := univ.filter (fun i : Fin (d + 1) => v ++ [i] ∈ T.S ∪ T.P)
  set u := T.lab v
  set p := T.lab v.dropLast
  have hpu : G.Adj p u := hcut.adj v (Finset.mem_union_left _ hv) hne
  have hp_mem : p ∈ G.neighborFinset u := (SimpleGraph.mem_neighborFinset G u p).2 hpu.symm
  have hmaps : ∀ i ∈ S_ch, T.lab (v ++ [i]) ∈ (G.neighborFinset u).erase p := by
    intro i hi
    have hmem : v ++ [i] ∈ T.S ∪ T.P := (Finset.mem_filter.1 hi).2
    have hadj : G.Adj u (T.lab (v ++ [i])) := by
      have := hcut.adj (v ++ [i]) hmem (by simp)
      simpa [u] using this
    have hne_p : T.lab (v ++ [i]) ≠ p := (hcut.no_back v i hmem).1 hne
    exact Finset.mem_erase.2 ⟨hne_p, (SimpleGraph.mem_neighborFinset G u _).2 hadj⟩
  have hinj : Set.InjOn (fun i => T.lab (v ++ [i])) (S_ch : Set (Fin (d + 1))) := by
    intro i hi j hj heq
    exact hcut.kids_inj v i j (Finset.mem_filter.1 hi).2 (Finset.mem_filter.1 hj).2 heq
  have hcard : S_ch.card ≤ ((G.neighborFinset u).erase p).card :=
    Finset.card_le_card_of_injOn (fun i => T.lab (v ++ [i])) hmaps hinj
  rw [Finset.card_erase_of_mem hp_mem, SimpleGraph.card_neighborFinset_eq_degree] at hcard
  have hdu := hdeg u
  unfold kidCount
  change S_ch.card ≤ d
  omega

lemma root_kids_mem_S {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {x : V} {T : Cut V d}
    (hcut : IsCut G d x none T) {m : ℕ} (hm1 : 1 ≤ m)
    (hmass : leafMass d none T < ((d : ℝ)⁻¹) ^ (2 * m)) :
    ∀ i : Fin (d + 1), [i] ∈ T.S := by
  have hmiss : missing d none T [] = 0 :=
    no_missing_lt hd hmass [] hcut.root_mem (by simp; omega)
  have hge : d + 1 ≤ (univ.filter (fun i : Fin (d + 1) => ([] ++ [i]) ∈ T.S ∪ T.P)).card := by
    unfold missing slotCount kidCount at hmiss
    simp only [and_self, ↓reduceIte] at hmiss
    omega
  have hle_u : (univ.filter (fun i : Fin (d + 1) => ([] ++ [i]) ∈ T.S ∪ T.P)).card ≤ d + 1 := by
    calc (univ.filter (fun i : Fin (d + 1) => ([] ++ [i]) ∈ T.S ∪ T.P)).card
        ≤ (univ : Finset (Fin (d + 1))).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = d + 1 := by simp
  have hall : univ.filter (fun i : Fin (d + 1) => ([] ++ [i]) ∈ T.S ∪ T.P) = univ :=
    Finset.eq_univ_of_card _ (by rw [Fintype.card_fin]; exact le_antisymm hle_u hge)
  intro i
  have hmem : [i] ∈ T.S ∪ T.P := by
    have : i ∈ univ.filter (fun j : Fin (d + 1) => ([] ++ [j]) ∈ T.S ∪ T.P) := by rw [hall]; simp
    simpa using (Finset.mem_filter.1 this).2
  rcases Finset.mem_union.1 hmem with hS | hP
  · exact hS
  · exfalso; have := no_real_leaf_le hd hmass [i] hP; simp at this; omega

lemma kidCount_eq_d_of_ne_nil {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1)
    {x : V} {T : Cut V d} (hcut : IsCut G d x none T) {m : ℕ}
    (hmass : leafMass d none T < ((d : ℝ)⁻¹) ^ (2 * m))
    {v : List (Fin (d + 1))} (hv : v ∈ T.S) (hne : v ≠ []) (hlen : v.length < m) :
    (univ.filter (fun i : Fin (d + 1) => v ++ [i] ∈ T.S ∪ T.P)).card = d := by
  have hmiss := no_missing_lt hd hmass v hv hlen
  have hle := kidCount_le_d_of_ne_nil hdeg hcut hv hne
  unfold missing slotCount kidCount at hmiss
  simp only [hne, false_and, ↓reduceIte] at hmiss
  unfold kidCount at hle
  omega

/-! ### Forward-branch occupancy bound via `SCAng.IsCritOccTree` and `sand_mem`/`sand_width` -/

lemma pFwd_near_inv_d {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1)
    {a x : V} (hax : G.Adj a x) {T : Cut V d} (hcut : IsCut G d x none T)
    {m : ℕ} (hm1 : 1 ≤ m) (hmass : leafMass d none T < ((d : ℝ)⁻¹) ^ (2 * m))
    (σ : V → Bool) {Csand : ℝ}
    (hwidth : ∀ h : ℕ, 1 ≤ h →
      |(SCAng.fwd d)^[h] 0 - (SCAng.fwd d)^[h - 1] 0| ≤ Csand / Real.sqrt h) :
    ∃ (ka : Fin (d + 1)) (pFwd : ℝ), [ka] ∈ T.S ∧ T.lab [ka] = a ∧
      SCHeat.marg (SCHeat.pinS T.S T.P T.lab σ) (fun _ => lamc d) [] =
        pFwd * (1 - SCHeat.marg (SCHeat.pinS T.S T.P T.lab σ) (fun _ => lamc d) [ka]) ∧
      |pFwd - (d : ℝ)⁻¹| ≤ Csand / Real.sqrt (m : ℝ) := by
  -- Find the root slot `ka` labelled `a`
  have hxa : G.Adj (T.lab []) a := by rw [hcut.root_lab]; exact hax.symm
  obtain ⟨ka, -, hlab_ka⟩ : ∃ ka : Fin (d + 1), [] ++ [ka] ∈ T.S ∪ T.P ∧ T.lab ([] ++ [ka]) = a := by
    rcases hcut.complete [] hcut.root_mem a hxa with ⟨h, -⟩ | ⟨-, h⟩ | h
    · exact absurd rfl h
    · exact absurd h (by simp)
    · exact h
  simp only [List.nil_append] at hlab_ka
  have hkaS : [ka] ∈ T.S := root_kids_mem_S hd hcut hm1 hmass ka
  -- Active children and canonical `Fin d`-indexing of forward slots
  let ch : List (Fin (d + 1)) → Finset (Fin (d + 1)) := fun v =>
    univ.filter (fun i : Fin (d + 1) => v ++ [i] ∈ T.S ∪ T.P)
  have hcard0 : ((univ : Finset (Fin (d + 1))).erase ka).card = d := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ ka), Finset.card_univ, Fintype.card_fin]
    omega
  let e0 : Fin d ≃ ↑((univ : Finset (Fin (d + 1))).erase ka) :=
    (Finset.equivFinOfCardEq hcard0).symm
  let childSlot : List (Fin (d + 1)) → Fin d → Fin (d + 1) := fun v =>
    if v = [] then fun i => (e0 i).1
    else if h : (ch v).card = d then fun i => ((Finset.equivFinOfCardEq h).symm i).1
    else fun _ => ⟨0, by omega⟩
  let embed : List (Fin d) → List (Fin (d + 1)) := fun γ =>
    γ.foldl (fun v i => v ++ [childSlot v i]) []
  have hembed_nil : embed [] = [] := rfl
  have hembed_concat : ∀ (γ : List (Fin d)) (i : Fin d),
      embed (γ ++ [i]) = embed γ ++ [childSlot (embed γ) i] := fun γ i => by
    simp [embed, List.foldl_append]
  have hembed_len : ∀ γ : List (Fin d), (embed γ).length = γ.length := by
    intro γ
    induction γ using List.reverseRecOn with
    | nil => simp [hembed_nil]
    | append_singleton γ' i ih => rw [hembed_concat]; simp [ih]
  have hembed_mem : ∀ γ : List (Fin d), γ.length ≤ m → embed γ ∈ T.S := by
    intro γ
    induction γ using List.reverseRecOn with
    | nil => intro _; exact hcut.root_mem
    | append_singleton γ' i ih =>
      intro hlen
      have hlen' : γ'.length < m := by simp at hlen; omega
      have hvS : embed γ' ∈ T.S := ih (by omega)
      rw [hembed_concat]
      by_cases hγ' : γ' = []
      · subst hγ'
        simpa [hembed_nil] using root_kids_mem_S hd hcut hm1 hmass (childSlot [] i)
      · have hvne : embed γ' ≠ [] := by
          intro h
          have := hembed_len γ'
          rw [h] at this
          exact hγ' (List.length_eq_zero_iff.1 this.symm)
        have hch : (ch (embed γ')).card = d :=
          kidCount_eq_d_of_ne_nil hd hdeg hcut hmass hvS hvne (by rwa [hembed_len])
        have hslot : childSlot (embed γ') i ∈ ch (embed γ') := by
          simp only [childSlot, hvne, ↓reduceIte, hch]
          exact ((Finset.equivFinOfCardEq hch).symm i).2
        have hmem : embed γ' ++ [childSlot (embed γ') i] ∈ T.S ∪ T.P :=
          (Finset.mem_filter.1 hslot).2
        rcases Finset.mem_union.1 hmem with hS | hP
        · exact hS
        · exfalso
          have hgt := no_real_leaf_le hd hmass _ hP
          simp only [List.length_append, List.length_singleton, hembed_len] at hgt
          omega
  -- Messages under `S_σ = pinS T.S T.P T.lab σ`
  set Sσ := SCHeat.pinS T.S T.P T.lab σ with hSσ_def
  set lam : List (Fin (d + 1)) → ℝ := fun _ => lamc d
  have hlam0 : ∀ v ∈ Sσ, 0 ≤ lam v := fun _ _ => (lamc_pos hd).le
  set pFwd : ℝ := SCAng.fwdV (lamc d) (fun i : Fin d => SCHeat.occMsg Sσ lam [childSlot [] i])
  let q : List (Fin d) → ℝ := fun γ => if γ = [] then pFwd else SCHeat.occMsg Sσ lam (embed γ)
  have hcrit : SCAng.IsCritOccTree d m q := by
    refine ⟨?_, ?_, ?_⟩
    · intro γ hγ
      by_cases hnil : γ = []
      · subst hnil
        simp only [q, ↓reduceIte, List.nil_append, List.cons_ne_self]
        congr 1
      · simp only [q, hnil, ↓reduceIte]
        set v := embed γ with hv_def
        have hvS : v ∈ T.S := hembed_mem γ (by omega)
        have hvlen : v.length < m := by rw [hv_def, hembed_len]; exact hγ
        have hvne : v ≠ [] := by
          intro h
          have := hembed_len γ
          rw [← hv_def, h] at this
          exact hnil (List.length_eq_zero_iff.1 this.symm)
        have hvSσ : v ∈ Sσ := mem_pinS_of_lt hd hcut hmass σ hvS hvlen
        have hch : (ch v).card = d := kidCount_eq_d_of_ne_nil hd hdeg hcut hmass hvS hvne hvlen
        have hrec := SCHeat.tree_rec Sσ lam hlam0 v
        rw [if_pos hvSσ] at hrec
        rw [hrec]
        unfold SCRP.parOcc SCAng.fwdV
        -- Reindex `∏ j : Fin (d + 1)` over `ch v` and then `Fin d`
        have hprod_eq : ∏ j : Fin (d + 1), (1 - SCHeat.occMsg Sσ lam (v ++ [j])) =
            ∏ i : Fin d, (1 - q (γ ++ [i])) := by
          have hsub : ∏ j ∈ ch v, (1 - SCHeat.occMsg Sσ lam (v ++ [j])) =
              ∏ j : Fin (d + 1), (1 - SCHeat.occMsg Sσ lam (v ++ [j])) := by
            refine Finset.prod_subset (Finset.subset_univ _) fun j _ hj => ?_
            have hnotSσ : v ++ [j] ∉ Sσ := by
              intro hmem
              have hS : v ++ [j] ∈ T.S := (Finset.mem_filter.1 hmem).1
              exact hj (Finset.mem_filter.2 ⟨Finset.mem_univ j, Finset.mem_union_left _ hS⟩)
            have h0 := SCHeat.tree_rec Sσ lam hlam0 (v ++ [j])
            rw [if_neg hnotSσ] at h0
            rw [h0, sub_zero]
          rw [← hsub]
          let e := (Finset.equivFinOfCardEq hch).symm
          have heq : ∀ i : Fin d, (1 - SCHeat.occMsg Sσ lam (v ++ [(e i).1])) =
              1 - q (γ ++ [i]) := fun i => by
            have hne' : γ ++ [i] ≠ [] := by simp
            simp only [q, hne', ↓reduceIte, hembed_concat, ← hv_def]
            have hcs : childSlot v i = (e i).1 := by
              simp only [childSlot, hvne, ↓reduceIte, hch]; rfl
            rw [hcs]
          calc ∏ j ∈ ch v, (1 - SCHeat.occMsg Sσ lam (v ++ [j]))
              = ∏ j : ↑(ch v), (1 - SCHeat.occMsg Sσ lam (v ++ [j.1])) :=
                (Finset.prod_coe_sort (ch v) _).symm
            _ = ∏ i : Fin d, (1 - SCHeat.occMsg Sσ lam (v ++ [(e i).1])) :=
                (Equiv.prod_comp e _).symm
            _ = ∏ i : Fin d, (1 - q (γ ++ [i])) := Finset.prod_congr rfl fun i _ => heq i
        rw [hprod_eq]
    · intro γ hγ
      have hne : γ ≠ [] := by intro h; rw [h] at hγ; simp at hγ; omega
      simp only [q, hne, ↓reduceIte]
      exact (occMsg_bounds Sσ lam hlam0 (embed γ)).1
    · intro γ hγ
      have hne : γ ≠ [] := by intro h; rw [h] at hγ; simp at hγ; omega
      simp only [q, hne, ↓reduceIte]
      exact (occMsg_bounds Sσ lam hlam0 (embed γ)).2
  -- Sandwich bound for `|pFwd - 1/d|`
  have hmem := SCAng.sand_mem hd hm1 hcrit
  have hfix := SCAng.sand_fixed hd hm1 (d := d)
  have hdist : |pFwd - (d : ℝ)⁻¹| ≤ Csand / Real.sqrt (m : ℝ) := by
    have hq0 : q [] = pFwd := by simp [q]
    rw [hq0] at hmem
    have hdiam : |pFwd - 1 / (d : ℝ)| ≤ |(SCAng.fwd d)^[m] 0 - (SCAng.fwd d)^[m - 1] 0| := by
      have := Set.abs_sub_le_of_uIcc_subset_uIcc (Set.uIcc_subset_uIcc hfix hmem)
      rwa [abs_sub_comm ((SCAng.fwd d)^[m - 1] 0)] at this
    simpa [one_div] using hdiam.trans (hwidth m hm1)
  -- Exact separation identity `marg [] = pFwd * (1 - marg [ka])`
  have hsep : SCHeat.marg Sσ lam [] = pFwd * (1 - SCHeat.marg Sσ lam [ka]) := by
    have hrootSσ : ([] : List (Fin (d + 1))) ∈ Sσ :=
      mem_pinS_of_lt hd hcut hmass σ hcut.root_mem (by simp; omega)
    set p0 := SCHeat.marg Sσ lam []
    set pk : Fin (d + 1) → ℝ := fun j => SCHeat.occMsg Sσ lam [j]
    have hp0_rec : p0 = SCRP.parOcc (lamc d) pk := by
      have h1 := SCHeat.tree_rec Sσ lam hlam0 []
      rw [if_pos hrootSσ, SCHeat.occMsg_nil] at h1
      simpa [p0, pk] using h1
    have hma : SCHeat.marg Sσ lam [ka] = (1 - p0) * pk ka := SCHeat.marg_nbr Sσ lam hlam0 ka
    have hprod_split : ∏ j : Fin (d + 1), (1 - pk j) =
        (1 - pk ka) * ∏ i : Fin d, (1 - pk (childSlot [] i)) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j => 1 - pk j) (Finset.mem_univ ka)]
      congr 1
      calc ∏ j ∈ Finset.univ.erase ka, (1 - pk j)
          = ∏ j : ↑(Finset.univ.erase ka), (1 - pk j.1) :=
            (Finset.prod_coe_sort (Finset.univ.erase ka) _).symm
        _ = ∏ i : Fin d, (1 - pk (e0 i).1) := (Equiv.prod_comp e0 _).symm
        _ = ∏ i : Fin d, (1 - pk (childSlot [] i)) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            simp [childSlot]
    set U : ℝ := lamc d * ∏ i : Fin d, (1 - pk (childSlot [] i))
    have hU0 : 0 ≤ U := mul_nonneg (lamc_pos hd).le
      (Finset.prod_nonneg fun i _ => by
        have hle : pk (childSlot [] i) ≤ 1 := (occMsg_bounds Sσ lam hlam0 [childSlot [] i]).2
        linarith)
    have hq_le : pk ka ≤ 1 := (occMsg_bounds Sσ lam hlam0 [ka]).2
    have h1q : 0 ≤ 1 - pk ka := by linarith
    have hpFwd_eq : pFwd = U / (1 + U) := rfl
    have hp0_eq : p0 = U * (1 - pk ka) / (1 + U * (1 - pk ka)) := by
      rw [hp0_rec]
      unfold SCRP.parOcc
      rw [hprod_split]
      have : lamc d * ((1 - pk ka) * ∏ i : Fin d, (1 - pk (childSlot [] i))) = U * (1 - pk ka) := by
        simp only [U]; ring
      rw [this]
    have hd1 : (0 : ℝ) < 1 + U := by linarith
    have hd2 : (0 : ℝ) < 1 + U * (1 - pk ka) := by nlinarith
    rw [hma, hpFwd_eq, hp0_eq]
    field_simp [hd1.ne', hd2.ne']
    ring
  exact ⟨ka, pFwd, hkaS, hlab_ka, hsep, hdist⟩

end CritFPTAS.SCCutsPre.N.p8_aux

namespace CritFPTAS.SCCutsPre.N

open CritFPTAS CritFPTAS.SCCutsPre CritFPTAS.SCCutsPre.N.p8_aux

/-- **[P8]** (cuts.md:80–84): `|M_i| ≤ C'(1+n_i)^{-1/2}` on any (P1) full cut in the critical law. -/
theorem p8_proof {d : ℕ} (hd : 2 ≤ d) (h7 : P7Stmt d) (h4 : P4Stmt d) (h6 : P6Stmt d)
    (hm : CutMarkovStmt d) : P8Stmt d := by
  obtain ⟨Cs, hCs, Hs⟩ := sRow_near_inv_d hd h7 h6
  obtain ⟨Csand, hCsand, Hsand⟩ := SCAng.sand_width hd
  intro K C
  set C' : ℝ := max (Real.sqrt (1 + ((C + 4 : ℕ) : ℝ))) (Cs + Csand * Real.sqrt ((C : ℝ) + 6))
  have hC'0 : 0 ≤ C' := le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
  refine ⟨C', hC'0, fun V _ _ G _ hdeg a x hax Vi hV0 hVi1 T hadm σ => ?_⟩
  set n := SCTransport.rIdx d Vi with hn_def
  by_cases hsmall : n < C + 4
  · -- Bounded `n`: use `|M_i| ≤ 1`
    have hM1 : |Mrow (muC G d) a x T σ| ≤ 1 := abs_Mrow_le_one hd G hax T σ
    have hsqpos : 0 < Real.sqrt (1 + (n : ℝ)) := Real.sqrt_pos.2 (by positivity)
    have hle : Real.sqrt (1 + (n : ℝ)) ≤ Real.sqrt (1 + ((C + 4 : ℕ) : ℝ)) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (by omega : 1 + n ≤ 1 + (C + 4)))
    calc |Mrow (muC G d) a x T σ| ≤ 1 := hM1
      _ = Real.sqrt (1 + (n : ℝ)) / Real.sqrt (1 + (n : ℝ)) := (div_self hsqpos.ne').symm
      _ ≤ Real.sqrt (1 + ((C + 4 : ℕ) : ℝ)) / Real.sqrt (1 + (n : ℝ)) :=
          div_le_div_of_nonneg_right hle hsqpos.le
      _ ≤ C' / Real.sqrt (1 + (n : ℝ)) :=
          div_le_div_of_nonneg_right (le_max_left _ _) hsqpos.le
  · -- Large `n ≥ C + 4`: use `CutMarkovStmt`, separation identity, (P7)+(P6), and `sand_width`
    push Not at hsmall
    -- Check boundary fibre mass
    set D : ℝ := ∑ τ, if (∀ z ∈ bdry d T, τ z = σ z) then muC G d τ else 0
    have hμ : ∀ τ, 0 ≤ muC G d τ :=
      (SCProb.hcMu_prob G (fun _ => lamc d) (fun _ => (lamc_pos hd).le)).1
    have hD0 : 0 ≤ D := Finset.sum_nonneg fun τ _ => by
      split_ifs
      · exact hμ τ
      · exact le_rfl
    rcases hD0.eq_or_lt with hDzero | hDpos
    · have hM0 : Mrow (muC G d) a x T σ = 0 := by
        unfold Mrow Mcut condE
        change _ / D = 0
        rw [← hDzero, div_zero]
      rw [hM0, abs_zero]
      exact div_nonneg hC'0 (Real.sqrt_nonneg _)
    · set m : ℕ := (n - C - 2) / 2
      have hm1 : 1 ≤ m := by omega
      have h2m : 2 * m + C + 2 ≤ n := by omega
      have hmass_lt : leafMass d none T < ((d : ℝ)⁻¹) ^ (2 * m) :=
        leafMass_lt_of_adm hd hdeg hV0 hVi1 hadm.mass h2m
      obtain ⟨ka, pFwd, hkaS, hlab_ka, hsep, hpFwd_near⟩ :=
        pFwd_near_inv_d hd hdeg hax hadm.cut hm1 hmass_lt σ Hsand
      -- Express `Yrow` as `rowObs` and apply `CutMarkovStmt`
      set s := sRow (muC G d) a x
      let w : Fin (d + 1) → ℝ := fun k => if k = ka then -s else 0
      have hw : ∀ k, w k ≠ 0 → [k] ∈ T.S := fun k hk => by
        by_cases heq : k = ka
        · rw [heq]; exact hkaS
        · exfalso; exact hk (if_neg heq)
      have hYeq : Yrow (muC G d) a x = rowObs T s (-1) w := by
        funext τ
        unfold Yrow rowObs
        rw [hadm.cut.root_lab]
        have hsum : ∑ k : Fin (d + 1), w k * occB (T.lab [k]) τ = (-s) * occB a τ := by
          simp only [w, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hlab_ka]
        rw [hsum]
        ring
      have hmark := hm V G (fun _ => lamc d) (fun _ => (lamc_pos hd).le) x none T hadm.cut
        (fun _ _ => lamc_pos hd) (fun _ h => by cases h) s (-1) w hw σ hDpos
      have hM_eq : Mrow (muC G d) a x T σ =
          (s - pFwd) * (1 - SCHeat.marg (SCHeat.pinS T.S T.P T.lab σ) (fun _ => lamc d) [ka]) := by
        unfold Mrow
        rw [hYeq]
        change Mcut (SCProb.hcMu G (fun _ => lamc d)) T (rowObs T s (-1) w) σ = _
        rw [hmark]
        unfold SCHeat.predObs
        rw [SCHeat.hcE_linObs]
        have hsum_m : ∑ k : Fin (d + 1),
            w k * SCHeat.marg (SCHeat.pinS T.S T.P T.lab σ) (fun _ => lamc d) [k] =
            (-s) * SCHeat.marg (SCHeat.pinS T.S T.P T.lab σ) (fun _ => lamc d) [ka] := by
          simp only [w, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        rw [hsum_m, hsep]
        ring
      have hma_b := marg_bounds (SCHeat.pinS T.S T.P T.lab σ) (fun _ => lamc d)
        (fun _ _ => (lamc_pos hd).le) [ka]
      have h1ma : |1 - SCHeat.marg (SCHeat.pinS T.S T.P T.lab σ) (fun _ => lamc d) [ka]| ≤ 1 := by
        rw [abs_of_nonneg (by linarith [hma_b.2])]
        linarith [hma_b.1]
      have hM_le : |Mrow (muC G d) a x T σ| ≤ |s - (d : ℝ)⁻¹| + |pFwd - (d : ℝ)⁻¹| := by
        rw [hM_eq, abs_mul]
        calc |s - pFwd| * |1 - SCHeat.marg (SCHeat.pinS T.S T.P T.lab σ) (fun _ => lamc d) [ka]|
            ≤ |s - pFwd| * 1 := mul_le_mul_of_nonneg_left h1ma (abs_nonneg _)
          _ = |s - pFwd| := mul_one _
          _ ≤ |s - (d : ℝ)⁻¹| + |pFwd - (d : ℝ)⁻¹| := by
              rw [abs_sub_comm pFwd]; exact abs_sub_le _ _ _
      have hs_near : |s - (d : ℝ)⁻¹| ≤ Cs / Real.sqrt (1 + (n : ℝ)) :=
        Hs V G hdeg a x hax Vi hV0 hVi1 (by omega)
      have hm_cmp : 1 / Real.sqrt (m : ℝ) ≤ Real.sqrt ((C : ℝ) + 6) / Real.sqrt (1 + (n : ℝ)) := by
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
        have hsm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.2 hmpos
        have hsn : 0 < Real.sqrt (1 + (n : ℝ)) := Real.sqrt_pos.2 (by positivity)
        have hlin : 1 + (n : ℝ) ≤ ((C : ℝ) + 6) * (m : ℝ) := by
          have hnat : 1 + n ≤ (C + 6) * m := by
            have h1 : n ≤ 2 * m + C + 3 := by omega
            have h2 : C + 4 ≤ (C + 4) * m := Nat.le_mul_of_pos_right _ hm1
            nlinarith
          exact_mod_cast hnat
        rw [div_le_div_iff₀ hsm hsn, one_mul, ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (C : ℝ) + 6)]
        exact Real.sqrt_le_sqrt hlin
      have hpFwd_n : |pFwd - (d : ℝ)⁻¹| ≤
          Csand * Real.sqrt ((C : ℝ) + 6) / Real.sqrt (1 + (n : ℝ)) := by
        calc |pFwd - (d : ℝ)⁻¹| ≤ Csand / Real.sqrt (m : ℝ) := hpFwd_near
          _ = Csand * (1 / Real.sqrt (m : ℝ)) := by ring
          _ ≤ Csand * (Real.sqrt ((C : ℝ) + 6) / Real.sqrt (1 + (n : ℝ))) :=
              mul_le_mul_of_nonneg_left hm_cmp hCsand
          _ = Csand * Real.sqrt ((C : ℝ) + 6) / Real.sqrt (1 + (n : ℝ)) := by ring
      calc |Mrow (muC G d) a x T σ|
          ≤ |s - (d : ℝ)⁻¹| + |pFwd - (d : ℝ)⁻¹| := hM_le
        _ ≤ Cs / Real.sqrt (1 + (n : ℝ)) +
            Csand * Real.sqrt ((C : ℝ) + 6) / Real.sqrt (1 + (n : ℝ)) :=
            add_le_add hs_near hpFwd_n
        _ = (Cs + Csand * Real.sqrt ((C : ℝ) + 6)) / Real.sqrt (1 + (n : ℝ)) := by ring
        _ ≤ C' / Real.sqrt (1 + (n : ℝ)) :=
            div_le_div_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)

end CritFPTAS.SCCutsPre.N

#print axioms CritFPTAS.SCCutsPre.N.p8_proof
