import CritFPTAS.SCCutsPreStmts
import CritFPTAS.SCCutsPreN_p1_profile
import CritFPTAS.SCCutsPreN_p11_r_le_n
import CritFPTAS.SCHeatFinal
import CritFPTAS.snprobFinal

/-!
CUTS-PRE node `p8_ext` (`proof/cuts.md:80-84`): proof of `P8ExtStmt`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CritFPTAS.SCCutsPre.N

open CritFPTAS.SCCutsPre

namespace p8_ext_aux

/-- Elementary exponential domination `k^7 ≤ 10000 * 2^k` (for `proof/cuts.md:80-84`). -/
lemma pow7_le_two_pow : ∀ k : ℕ, k ^ 7 ≤ 10000 * 2 ^ k
  | 0 => by norm_num
  | k + 1 => by
    by_cases hk : k < 10
    · interval_cases k <;> norm_num
    · have hk10 : 10 ≤ k := Nat.le_of_not_lt hk
      have ih := pow7_le_two_pow k
      have hstep : (k + 1) ^ 7 ≤ 2 * k ^ 7 := by
        have h1 : 10 * (k + 1) ≤ 11 * k := by omega
        have h2 : (10 * (k + 1)) ^ 7 ≤ (11 * k) ^ 7 := Nat.pow_le_pow_left h1 7
        rw [mul_pow, mul_pow] at h2
        have h3 : 11 ^ 7 * k ^ 7 ≤ (2 * 10 ^ 7) * k ^ 7 :=
          Nat.mul_le_mul_right _ (by norm_num)
        have h4 : 10 ^ 7 * (k + 1) ^ 7 ≤ 10 ^ 7 * (2 * k ^ 7) := by
          calc 10 ^ 7 * (k + 1) ^ 7 ≤ 11 ^ 7 * k ^ 7 := h2
            _ ≤ (2 * 10 ^ 7) * k ^ 7 := h3
            _ = 10 ^ 7 * (2 * k ^ 7) := by ring
        exact Nat.le_of_mul_le_mul_left h4 (by positivity)
      calc (k + 1) ^ 7 ≤ 2 * k ^ 7 := hstep
        _ ≤ 2 * (10000 * 2 ^ k) := Nat.mul_le_mul_left 2 ih
        _ = 10000 * 2 ^ (k + 1) := by ring

/-- Bounded Lipschitz odds comparison (`proof/cuts.md:84`). -/
lemma odds_lip {lam lamC r₁ r₂ : ℝ} (hl0 : 0 ≤ lam) (hlC : lam ≤ lamC)
    (hr₁0 : 0 ≤ r₁) (hr₁1 : r₁ ≤ 1) (hr₂0 : 0 ≤ r₂) (hr₂1 : r₂ ≤ 1) :
    |lam * r₁ / (1 + lam * r₁) - lam * r₂ / (1 + lam * r₂)| ≤
      (1 + lamC) ^ 2 * |lamC * r₁ / (1 + lamC * r₁) - lamC * r₂ / (1 + lamC * r₂)| := by
  have hC0 : 0 ≤ lamC := le_trans hl0 hlC
  have h1l : 1 ≤ 1 + lam * r₁ := by nlinarith
  have h2l : 1 ≤ 1 + lam * r₂ := by nlinarith
  have h1C : 1 ≤ 1 + lamC * r₁ := by nlinarith
  have h2C : 1 ≤ 1 + lamC * r₂ := by nlinarith
  have h1C_le : 1 + lamC * r₁ ≤ 1 + lamC := by nlinarith
  have h2C_le : 1 + lamC * r₂ ≤ 1 + lamC := by nlinarith
  have hdl : 0 < (1 + lam * r₁) * (1 + lam * r₂) := by positivity
  have hdC : 0 < (1 + lamC * r₁) * (1 + lamC * r₂) := by positivity
  have heq_l : lam * r₁ / (1 + lam * r₁) - lam * r₂ / (1 + lam * r₂) =
      lam * (r₁ - r₂) / ((1 + lam * r₁) * (1 + lam * r₂)) := by
    field_simp; ring
  have heq_C : lamC * r₁ / (1 + lamC * r₁) - lamC * r₂ / (1 + lamC * r₂) =
      lamC * (r₁ - r₂) / ((1 + lamC * r₁) * (1 + lamC * r₂)) := by
    field_simp; ring
  rw [heq_l, heq_C, abs_div, abs_div, abs_of_pos hdl, abs_of_pos hdC,
    abs_mul, abs_mul, abs_of_nonneg hl0, abs_of_nonneg hC0]
  calc lam * |r₁ - r₂| / ((1 + lam * r₁) * (1 + lam * r₂))
      ≤ lam * |r₁ - r₂| := div_le_self (by positivity) (by nlinarith)
    _ ≤ lamC * |r₁ - r₂| := mul_le_mul_of_nonneg_right hlC (abs_nonneg _)
    _ = ((1 + lamC * r₁) * (1 + lamC * r₂)) *
          (lamC * |r₁ - r₂| / ((1 + lamC * r₁) * (1 + lamC * r₂))) := by
        field_simp
    _ ≤ (1 + lamC) ^ 2 *
          (lamC * |r₁ - r₂| / ((1 + lamC * r₁) * (1 + lamC * r₂))) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        nlinarith

/-- Two points in `Set.uIcc a b` lie within `|a - b|`. -/
lemma abs_sub_le_of_mem_uIcc {a b x y : ℝ} (hx : x ∈ Set.uIcc a b) (hy : y ∈ Set.uIcc a b) :
    |x - y| ≤ |a - b| := by
  rcases le_total a b with hab | hab
  · rw [Set.uIcc_of_le hab] at hx hy
    rw [abs_of_nonpos (sub_nonpos.2 hab), neg_sub, abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]
  · rw [Set.uIcc_of_ge hab] at hx hy
    rw [abs_of_nonneg (sub_nonneg.2 hab), abs_le]
    constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

/-- `Ex (hcMu G lam) (occB x) = hcOcc G lam (univ.erase a) x` when `lam a = 0`. -/
lemma ex_hcMu_occB_eq_hcOcc {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (lam : V → ℝ) {a : V} (ha : lam a = 0) (x : V) :
    Ex (SCProb.hcMu G lam) (occB x) = SCClock.hcOcc G lam (univ.erase a) x := by
  have hS : ∀ z : V, z ∉ (univ.erase a : Finset V) → lam z = 0 := by
    intro z hz
    simp only [mem_erase, mem_univ, and_true, not_not] at hz
    rwa [hz]
  have hden : ∑ τ, SCProb.hcWeight G lam τ = SCClock.Zw G lam (univ.erase a) := by
    have h := SCProb.hc_transfer G lam (univ.erase a) hS (fun _ => (1 : ℝ))
    simpa [SCClock.Zw] using h
  have hnum : ∑ τ, SCProb.hcWeight G lam τ * occB x τ =
      ∑ I ∈ indepSets G (univ.erase a), (∏ v ∈ I, lam v) * SCClock.occ x I := by
    have h := SCProb.hc_transfer G lam (univ.erase a) hS (SCClock.occ x)
    refine Eq.trans ?_ h
    refine sum_congr rfl fun τ _ => ?_
    congr 1
    simp [occB, SCClock.occ, SCProb.occSet]
  unfold Ex SCProb.hcMu SCClock.hcOcc SCClock.hcE
  calc ∑ τ, SCProb.hcWeight G lam τ / (∑ σ, SCProb.hcWeight G lam σ) * occB x τ
      = (∑ τ, SCProb.hcWeight G lam τ * occB x τ) / ∑ σ, SCProb.hcWeight G lam σ := by
        rw [sum_div]
        refine sum_congr rfl fun τ _ => by rw [div_mul_eq_mul_div]
    _ = (∑ I ∈ indepSets G (univ.erase a), (∏ v ∈ I, lam v) * SCClock.occ x I) /
          SCClock.Zw G lam (univ.erase a) := by
        rw [hnum, hden]

/-- Odds ratio representation of `hcOcc` at `lam` and at `Function.update lam x lamC`. -/
lemma hcOcc_odds_rep {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v) {U : Finset V} {x : V} (hx : x ∈ U)
    {lamC : ℝ} (hlamC : 0 ≤ lamC) :
    ∃ r : ℝ, 0 ≤ r ∧ r ≤ 1 ∧
      SCClock.hcOcc G lam U x = lam x * r / (1 + lam x * r) ∧
      SCClock.hcOcc G (Function.update lam x lamC) U x = lamC * r / (1 + lamC * r) := by
  set Z0 := SCClock.Zw G lam (U.erase x) with hZ0_def
  set Z1 := SCClock.Zw G lam (delN G U x) with hZ1_def
  have hZ0 : 0 < Z0 := SCClock.Zw_pos hlam (U.erase x)
  have hZ1 : 0 < Z1 := SCClock.Zw_pos hlam (delN G U x)
  have hsub : indepSets G (delN G U x) ⊆ indepSets G (U.erase x) := by
    intro I hI
    rw [SCClock.mem_indepSets] at hI ⊢
    exact ⟨hI.1.trans (filter_subset _ _), hI.2⟩
  have hZ1_le : Z1 ≤ Z0 :=
    sum_le_sum_of_subset_of_nonneg hsub fun I _ _ => prod_nonneg fun v _ => hlam v
  set r := Z1 / Z0 with hr_def
  have hr0 : 0 ≤ r := div_nonneg hZ1.le hZ0.le
  have hr1 : r ≤ 1 := (div_le_one hZ0).2 hZ1_le
  refine ⟨r, hr0, hr1, ?_, ?_⟩
  · rw [SCClock.hcOcc_eq hlam hx, SCClock.Zw_delete lam hx, ← hZ0_def, ← hZ1_def]
    have hden : 0 < Z0 + lam x * Z1 := by nlinarith [hlam x]
    have hden' : 0 < 1 + lam x * r := by nlinarith [hlam x]
    rw [hr_def]
    field_simp
  · set lam' := Function.update lam x lamC with hlam'_def
    have hlam' : ∀ v, 0 ≤ lam' v := fun v => by
      by_cases hv : v = x
      · simp [hlam'_def, hv, hlamC]
      · simp [hlam'_def, hv, hlam v]
    have hZ0' : SCClock.Zw G lam' (U.erase x) = Z0 := by
      refine SCClock.Zw_congr fun v hv => ?_
      have hne : v ≠ x := (mem_erase.1 hv).1
      simp [hlam'_def, hne]
    have hZ1' : SCClock.Zw G lam' (delN G U x) = Z1 := by
      refine SCClock.Zw_congr fun v hv => ?_
      have hne : v ≠ x := (mem_erase.1 (mem_filter.1 hv).1).1
      simp [hlam'_def, hne]
    rw [SCClock.hcOcc_eq hlam' hx, SCClock.Zw_delete lam' hx, hZ0', hZ1',
      show lam' x = lamC by simp [hlam'_def]]
    have hden : 0 < Z0 + lamC * Z1 := by nlinarith
    have hden' : 0 < 1 + lamC * r := by nlinarith
    rw [hr_def]
    field_simp

/-- Conditional centered occupancy is bounded in magnitude by `1`. -/
lemma abs_mcut_le_one {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (G : SimpleGraph V) [DecidableRel G.Adj] {lam : V → ℝ} (hlam : ∀ v, 0 ≤ lam v)
    (x : V) (T : Cut V d) (σ : V → Bool) :
    |Mcut (SCProb.hcMu G lam) T (fun τ => Ex (SCProb.hcMu G lam) (occB x) - occB x τ) σ| ≤ 1 := by
  obtain ⟨hμ0, hμ1⟩ := SCProb.hcMu_prob G lam hlam
  set μ := SCProb.hcMu G lam
  have hocc : ∀ τ, 0 ≤ occB x τ ∧ occB x τ ≤ 1 := fun τ => by
    unfold occB; split_ifs <;> norm_num
  have hEx0 : 0 ≤ Ex μ (occB x) :=
    sum_nonneg fun τ _ => mul_nonneg (hμ0 τ) (hocc τ).1
  have hEx1 : Ex μ (occB x) ≤ 1 := by
    calc Ex μ (occB x) = ∑ τ, μ τ * occB x τ := rfl
      _ ≤ ∑ τ, μ τ * 1 := sum_le_sum fun τ _ => mul_le_mul_of_nonneg_left (hocc τ).2 (hμ0 τ)
      _ = 1 := by simp [hμ1]
  have hf : ∀ τ, |Ex μ (occB x) - occB x τ| ≤ 1 := fun τ =>
    abs_le.2 ⟨by linarith [(hocc τ).2], by linarith [(hocc τ).1]⟩
  unfold Mcut condE
  set D := ∑ τ, if (∀ z ∈ bdry d T, τ z = σ z) then μ τ else 0 with hD_def
  have hD0 : 0 ≤ D := sum_nonneg fun τ _ => by split_ifs; exacts [hμ0 τ, le_rfl]
  by_cases hDz : D = 0
  · rw [hDz, div_zero, abs_zero]; norm_num
  · have hDpos : 0 < D := lt_of_le_of_ne hD0 (Ne.symm hDz)
    rw [abs_div, abs_of_pos hDpos, div_le_one hDpos]
    calc |∑ τ, if (∀ z ∈ bdry d T, τ z = σ z) then μ τ * (Ex μ (occB x) - occB x τ) else 0|
        ≤ ∑ τ, |if (∀ z ∈ bdry d T, τ z = σ z) then μ τ * (Ex μ (occB x) - occB x τ) else 0| :=
          abs_sum_le_sum_abs _ _
      _ ≤ D := sum_le_sum fun τ _ => by
          split_ifs
          · rw [abs_mul, abs_of_nonneg (hμ0 τ)]
            nlinarith [hμ0 τ, hf τ]
          · simp

/-- `0 < Vc G d W x ≤ 1` for nonnegative `W` and bounded degree. -/
lemma Vc_pos_and_le_one {d : ℕ} (hd : 2 ≤ d) {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1)
    {W : V → ℝ} (hW : ∀ z, 0 ≤ W z) (x : V) :
    0 < Vc G d W x ∧ Vc G d W x ≤ 1 := by
  refine ⟨?_, min_le_left _ _⟩
  have hcard : 0 < (Fintype.card V : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr ⟨x⟩
  have hg : ∀ y, 0 ≤ SCPos0.posE G d y + (Fintype.card V : ℝ)⁻¹ + cutCharge G d y := fun y =>
    add_nonneg (add_nonneg (SCPos0.posE_nonneg G d y) (by positivity))
      (N.cutCharge_nonneg hd G hdeg y)
  have hself := N.self_le_sop G d hg x
  have hpos_x : 0 < SCPos0.posE G d x + (Fintype.card V : ℝ)⁻¹ + cutCharge G d x := by
    have h1 := SCPos0.posE_nonneg G d x
    have h2 : 0 < (Fintype.card V : ℝ)⁻¹ := inv_pos.2 hcard
    have h3 := N.cutCharge_nonneg hd G hdeg x
    linarith
  have hV0_pos : 0 < V0c G d x := by
    unfold V0c SCTransport.V0
    exact lt_min zero_lt_one (lt_of_lt_of_le hpos_x hself)
  have hSW : 0 ≤ SCTransport.Sop G d W x := N.sop_nonneg G d hW x
  unfold Vc SCTransport.Vfun
  exact lt_min zero_lt_one (by linarith [show SCTransport.V0 G d (cutCharge G d) x = V0c G d x from rfl])

/-- Leaf depth lower bound from (P1) mass (`proof/cuts.md:84`). -/
lemma leaf_depth_lb {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V] [DecidableEq V]
    {G Gm : SimpleGraph V} [DecidableRel G.Adj] {K C : ℕ} {x a : V} {Vi : ℝ} {T : Cut V d}
    (hVi : 0 < Vi) (hVi1 : Vi ≤ 1)
    (hadm : IsAdmCut G d Gm K C x (some a) (SCTransport.rIdx d Vi) Vi T) :
    (∀ γ ∈ T.P, (SCTransport.rIdx d Vi - (C + 1)) / 2 ≤ γ.length) ∧
    (∀ γ ∈ T.S, 0 < missing d (some a) T γ → (SCTransport.rIdx d Vi - (C + 1)) / 2 ≤ γ.length + 1) := by
  set n := SCTransport.rIdx d Vi with hn_def
  have hd1 : (1 : ℝ) < d := by exact_mod_cast (by omega : 1 < d)
  have hd0 : (0 : ℝ) < d := by linarith
  have hdi : (0 : ℝ) ≤ (d : ℝ)⁻¹ := inv_nonneg.2 hd0.le
  have hup : Vi ≤ (d : ℝ) * ((d : ℝ)⁻¹) ^ n := N.rIdx_upper hd hVi hVi1
  have hC_le : (C : ℝ) ≤ (d : ℝ) ^ C := by
    have h1 : C ≤ 2 ^ C := Nat.le_of_lt Nat.lt_two_pow_self
    have h2 : 2 ^ C ≤ d ^ C := Nat.pow_le_pow_left hd C
    exact_mod_cast h1.trans h2
  have hmass : leafMass d (some a) T ≤ (d : ℝ) ^ (C + 1) * ((d : ℝ)⁻¹) ^ n := by
    calc leafMass d (some a) T ≤ (C : ℝ) * Vi := hadm.mass
      _ ≤ (C : ℝ) * ((d : ℝ) * ((d : ℝ)⁻¹) ^ n) :=
          mul_le_mul_of_nonneg_left hup (Nat.cast_nonneg C)
      _ = ((C : ℝ) * d) * ((d : ℝ)⁻¹) ^ n := by ring
      _ ≤ ((d : ℝ) ^ C * d) * ((d : ℝ)⁻¹) ^ n := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hdi n)
          exact mul_le_mul_of_nonneg_right hC_le hd0.le
      _ = (d : ℝ) ^ (C + 1) * ((d : ℝ)⁻¹) ^ n := by rw [pow_succ]
  have hkey : ∀ k : ℕ, ((d : ℝ)⁻¹) ^ (2 * k) ≤ leafMass d (some a) T →
      (n - (C + 1)) / 2 ≤ k := by
    intro k hk
    have h1 : ((d : ℝ)⁻¹) ^ (2 * k) ≤ (d : ℝ) ^ (C + 1) * ((d : ℝ)⁻¹) ^ n := hk.trans hmass
    have hpos : 0 < (d : ℝ) ^ (2 * k) * (d : ℝ) ^ n := by positivity
    have h2 := mul_le_mul_of_nonneg_right h1 hpos.le
    have hL : ((d : ℝ)⁻¹) ^ (2 * k) * ((d : ℝ) ^ (2 * k) * (d : ℝ) ^ n) = (d : ℝ) ^ n := by
      rw [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hd0.ne', one_pow, one_mul]
    have hR : (d : ℝ) ^ (C + 1) * ((d : ℝ)⁻¹) ^ n * ((d : ℝ) ^ (2 * k) * (d : ℝ) ^ n) =
        (d : ℝ) ^ (C + 1 + 2 * k) := by
      have e : ((d : ℝ)⁻¹) ^ n * (d : ℝ) ^ n = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hd0.ne', one_pow]
      calc (d : ℝ) ^ (C + 1) * ((d : ℝ)⁻¹) ^ n * ((d : ℝ) ^ (2 * k) * (d : ℝ) ^ n)
          = (d : ℝ) ^ (C + 1) * (d : ℝ) ^ (2 * k) * (((d : ℝ)⁻¹) ^ n * (d : ℝ) ^ n) := by ring
        _ = (d : ℝ) ^ (C + 1) * (d : ℝ) ^ (2 * k) * 1 := by rw [e]
        _ = (d : ℝ) ^ (C + 1 + 2 * k) := by rw [mul_one, ← pow_add]
    rw [hL, hR] at h2
    have hle : n ≤ C + 1 + 2 * k := (pow_le_pow_iff_right₀ hd1).1 h2
    omega
  refine ⟨fun γ hγ => hkey γ.length ?_, fun γ hγ hmiss => hkey (γ.length + 1) ?_⟩
  · unfold leafMass
    have h1 : ((d : ℝ)⁻¹) ^ (2 * γ.length) ≤ ∑ δ ∈ T.P, ((d : ℝ)⁻¹) ^ (2 * δ.length) :=
      single_le_sum (f := fun δ : List (Fin (d + 1)) => ((d : ℝ)⁻¹) ^ (2 * δ.length))
        (fun δ _ => pow_nonneg hdi _) hγ
    have h2 : 0 ≤ ∑ δ ∈ T.S, (missing d (some a) T δ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (δ.length + 1)) :=
      sum_nonneg fun δ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hdi _)
    linarith
  · unfold leafMass
    have h1 : 0 ≤ ∑ δ ∈ T.P, ((d : ℝ)⁻¹) ^ (2 * δ.length) :=
      sum_nonneg fun δ _ => pow_nonneg hdi _
    have hm1 : (1 : ℝ) ≤ (missing d (some a) T γ : ℝ) := by exact_mod_cast hmiss
    have h2 : ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1)) ≤
        (missing d (some a) T γ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1)) := by
      simpa using mul_le_mul_of_nonneg_right hm1 (pow_nonneg hdi (2 * (γ.length + 1)))
    have h3 : (missing d (some a) T γ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (γ.length + 1)) ≤
        ∑ δ ∈ T.S, (missing d (some a) T δ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (δ.length + 1)) :=
      single_le_sum
        (f := fun δ : List (Fin (d + 1)) =>
          (missing d (some a) T δ : ℝ) * ((d : ℝ)⁻¹) ^ (2 * (δ.length + 1)))
        (fun δ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hdi _)) hγ
    linarith

/-- Every interior word of a forward cut has at most `d` children in `T.S ∪ T.P`. -/
lemma kidCount_le_d {d : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1)
    {x a : V} {T : Cut V d} (hcut : IsCut G d x (some a) T) (hxa : G.Adj x a)
    {v : List (Fin (d + 1))} (hv : v ∈ T.S) : kidCount d T v ≤ d := by
  set U := univ.filter (fun i : Fin (d + 1) => v ++ [i] ∈ T.S ∪ T.P) with hU_def
  let f : Fin (d + 1) → V := fun i => T.lab (v ++ [i])
  have hinj : Set.InjOn f (U : Set (Fin (d + 1))) := fun i hi j hj hij =>
    hcut.kids_inj v i j (mem_filter.1 hi).2 (mem_filter.1 hj).2 hij
  have hsub : U.image f ⊆ G.neighborFinset (T.lab v) := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hu
    have hmem : v ++ [i] ∈ T.S ∪ T.P := (mem_filter.1 hi).2
    have hadj := hcut.adj (v ++ [i]) hmem (by simp)
    simp only [List.dropLast_concat] at hadj
    exact (SimpleGraph.mem_neighborFinset G _ _).2 hadj
  have hex : ∃ w ∈ G.neighborFinset (T.lab v), w ∉ U.image f := by
    by_cases hv0 : v = []
    · subst hv0
      refine ⟨a, (SimpleGraph.mem_neighborFinset G _ _).2 (by simpa [hcut.root_lab] using hxa), ?_⟩
      intro ha_mem
      obtain ⟨i, hi, hi_eq⟩ := mem_image.1 ha_mem
      have hnb := (hcut.no_back [] i (mem_filter.1 hi).2).2 rfl
      exact hnb (congrArg some hi_eq.symm)
    · refine ⟨T.lab v.dropLast, ?_, ?_⟩
      · exact (SimpleGraph.mem_neighborFinset G _ _).2
          (hcut.adj v (mem_union_left _ hv) hv0).symm
      · intro hw_mem
        obtain ⟨i, hi, hi_eq⟩ := mem_image.1 hw_mem
        exact (hcut.no_back v i (mem_filter.1 hi).2).1 hv0 hi_eq
  obtain ⟨w, hw_nbr, hw_not⟩ := hex
  have hins : insert w (U.image f) ⊆ G.neighborFinset (T.lab v) :=
    insert_subset_iff.2 ⟨hw_nbr, hsub⟩
  have hcard : U.card + 1 ≤ d + 1 := by
    calc U.card + 1 = (U.image f).card + 1 := by rw [card_image_of_injOn hinj]
      _ = (insert w (U.image f)).card := (card_insert_of_notMem hw_not).symm
      _ ≤ (G.neighborFinset (T.lab v)).card := card_le_card hins
      _ = G.degree (T.lab v) := G.card_neighborFinset_eq_degree (v := T.lab v)
      _ ≤ d + 1 := hdeg (T.lab v)
  change U.card ≤ d
  omega

/-- Every `SCHeat.occMsg` lies in `[0, 1]` for nonnegative activities. -/
lemma occMsg_bounds {α : Type*} [Fintype α] [DecidableEq α] (S : Finset (List α))
    {lam : List α → ℝ} (hlam : ∀ u, 0 ≤ lam u) (v : List α) :
    0 ≤ SCHeat.occMsg S lam v ∧ SCHeat.occMsg S lam v ≤ 1 := by
  set A := SCHeat.subtree S v
  have hwt : ∀ I : SCHeat.Cfg A, 0 ≤ SCHeat.wt A lam I := fun I =>
    prod_nonneg fun u _ => hlam u
  have hempty : (∅ : Finset (List α)) ∈ indepSets (SCHeat.treeG α) A :=
    SCClock.empty_mem_indepSets A
  have hZ1 : 1 ≤ SCHeat.hcZ A lam := by
    unfold SCHeat.hcZ
    have h1 := single_le_sum (f := fun I : SCHeat.Cfg A => SCHeat.wt A lam I)
      (fun I _ => hwt I) (mem_univ (⟨∅, hempty⟩ : SCHeat.Cfg A))
    simpa [SCHeat.wt, SCAn.Poisson.hcWt] using h1
  have hZpos : 0 < SCHeat.hcZ A lam := lt_of_lt_of_le one_pos hZ1
  have hind : ∀ I : SCHeat.Cfg A, 0 ≤ SCHeat.ind v I.1 ∧ SCHeat.ind v I.1 ≤ 1 := fun I => by
    unfold SCHeat.ind; split_ifs <;> norm_num
  unfold SCHeat.occMsg SCHeat.marg SCHeat.hcE
  refine ⟨div_nonneg (sum_nonneg fun I _ => mul_nonneg (hwt I) (hind I).1) hZpos.le,
    (div_le_one hZpos).2 ?_⟩
  calc ∑ I : SCHeat.Cfg A, SCHeat.wt A lam I * SCHeat.ind v I.1
      ≤ ∑ I : SCHeat.Cfg A, SCHeat.wt A lam I * 1 :=
        sum_le_sum fun I _ => mul_le_mul_of_nonneg_left (hind I).2 (hwt I)
    _ = SCHeat.hcZ A lam := by simp [SCHeat.hcZ]

/-- Embed `Fin d`-words into `Fin (d+1)`-words following a child selection map `ch`. -/
def embed {d : ℕ} (ch : List (Fin (d + 1)) → Fin d → Fin (d + 1)) :
    List (Fin (d + 1)) → List (Fin d) → List (Fin (d + 1))
  | pref, [] => pref
  | pref, j :: rest => embed ch (pref ++ [ch pref j]) rest

lemma embed_append {d : ℕ} (ch : List (Fin (d + 1)) → Fin d → Fin (d + 1))
    (pref : List (Fin (d + 1))) (δ₁ δ₂ : List (Fin d)) :
    embed ch pref (δ₁ ++ δ₂) = embed ch (embed ch pref δ₁) δ₂ := by
  induction δ₁ generalizing pref with
  | nil => rfl
  | cons j rest ih => simpa [embed] using ih (pref ++ [ch pref j])

lemma embed_length {d : ℕ} (ch : List (Fin (d + 1)) → Fin d → Fin (d + 1))
    (pref : List (Fin (d + 1))) (δ : List (Fin d)) :
    (embed ch pref δ).length = pref.length + δ.length := by
  induction δ generalizing pref with
  | nil => simp [embed]
  | cons j rest ih =>
    simp only [embed, ih, List.length_append, List.length_cons, List.length_nil]
    omega

/-- Critical tree comparison on a forward cut with minimum leaf depth `M = R + 1` (`proof/cuts.md:84`). -/
lemma tree_crit_near {d : ℕ} (hd : 2 ≤ d) {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hdeg : ∀ v, G.degree v ≤ d + 1)
    {x a : V} (hxa : G.Adj x a) {lam : V → ℝ} (hlam0 : ∀ v, 0 ≤ lam v)
    {T : Cut V d} (hcut : IsCut G d x (some a) T)
    (hlam_strict : ∀ γ ∈ T.S, γ ≠ [] → lam (T.lab γ) = lamc d)
    {R : ℕ} (hR : 1 ≤ R)
    (hP_lb : ∀ γ ∈ T.P, R + 1 ≤ γ.length)
    (hS_lb : ∀ γ ∈ T.S, 0 < missing d (some a) T γ → R + 1 ≤ γ.length + 1)
    (σ : V → Bool) {Cw : ℝ}
    (hCw : ∀ h : ℕ, 1 ≤ h → |(SCAng.fwd d)^[h] 0 - (SCAng.fwd d)^[h - 1] 0| ≤ Cw / Real.sqrt h) :
    let Spin := SCHeat.pinS T.S T.P T.lab σ
    let lamT := fun γ : List (Fin (d + 1)) => lam (T.lab γ)
    ([] : List (Fin (d + 1))) ∈ Spin ∧
      |SCRP.parOcc (lamc d) (fun i : Fin (d + 1) => SCHeat.occMsg Spin lamT [i]) - (d : ℝ)⁻¹| ≤
        Cw / Real.sqrt R := by
  classical
  intro Spin lamT
  have hlamT0 : ∀ γ, 0 ≤ lamT γ := fun γ => hlam0 (T.lab γ)
  -- For `v ∈ T.S` with `v.length < R`, `v ∈ Spin` and `v` has exactly `d` children in `T.S`
  have hmem_pin : ∀ v ∈ T.S, v.length < R → v ∈ Spin := by
    intro v hv hlen
    refine mem_filter.2 ⟨hv, fun γ hγ hpar => ?_⟩
    exfalso
    have hγne : γ ≠ [] := by
      rintro rfl
      exact Finset.disjoint_left.1 hcut.disj hcut.root_mem hγ
    have hγlen : γ.length = v.length + 1 := by
      have := List.length_dropLast (xs := γ)
      rw [hpar] at this
      have : 1 ≤ γ.length := List.length_pos_of_ne_nil hγne
      omega
    have := hP_lb γ hγ
    omega
  let U : List (Fin (d + 1)) → Finset (Fin (d + 1)) := fun v =>
    univ.filter (fun i : Fin (d + 1) => v ++ [i] ∈ T.S)
  have hU_card : ∀ v ∈ T.S, v.length < R → (U v).card = d := by
    intro v hv hlen
    have hmiss0 : missing d (some a) T v = 0 := by
      by_contra hne
      have hpos : 0 < missing d (some a) T v := Nat.pos_of_ne_zero hne
      have := hS_lb v hv hpos
      omega
    have hslot : slotCount d (some a) v = d := by simp [slotCount]
    have hle : kidCount d T v ≤ d := kidCount_le_d hdeg hcut hxa hv
    have hge : d ≤ kidCount d T v := by
      unfold missing at hmiss0
      rw [hslot] at hmiss0
      omega
    have hU_eq : U v = univ.filter (fun i : Fin (d + 1) => v ++ [i] ∈ T.S ∪ T.P) := by
      ext i
      simp only [U, mem_filter, mem_univ, true_and, mem_union]
      refine ⟨Or.inl, fun h => h.elim id fun hP => ?_⟩
      have := hP_lb (v ++ [i]) hP
      simp at this
      omega
    rw [hU_eq]
    change kidCount d T v = d
    omega
  refine ⟨hmem_pin [] hcut.root_mem (by simp; omega), ?_⟩
  let ch : List (Fin (d + 1)) → Fin d → Fin (d + 1) := fun v j =>
    if h : (U v).card = d then
      ((Fintype.equivFinOfCardEq (α := ↥(U v)) (by rw [Fintype.card_coe, h])).symm j).1
    else 0
  have hch_mem : ∀ v, (U v).card = d → ∀ j : Fin d, ch v j ∈ U v := fun v h j => by
    simp only [ch, dif_pos h]
    exact ((Fintype.equivFinOfCardEq (α := ↥(U v)) (by rw [Fintype.card_coe, h])).symm j).2
  have hch_inj : ∀ v, (U v).card = d → Function.Injective (ch v) := fun v h j₁ j₂ heq => by
    simp only [ch, dif_pos h] at heq
    exact ((Fintype.equivFinOfCardEq (α := ↥(U v)) (by rw [Fintype.card_coe, h])).symm).injective
      (Subtype.ext heq)
  have hch_surj : ∀ v, (U v).card = d → ∀ i ∈ U v, ∃ j : Fin d, ch v j = i := fun v h i hi => by
    refine ⟨Fintype.equivFinOfCardEq (α := ↥(U v)) (by rw [Fintype.card_coe, h]) ⟨i, hi⟩, ?_⟩
    simp only [ch, dif_pos h, Equiv.symm_apply_apply]
  let φ : List (Fin d) → List (Fin (d + 1)) := embed ch []
  have hφ_nil : φ [] = [] := rfl
  have hφ_snoc : ∀ δ j, φ (δ ++ [j]) = φ δ ++ [ch (φ δ) j] := fun δ j => by
    change embed ch [] (δ ++ [j]) = embed ch [] δ ++ [ch (embed ch [] δ) j]
    rw [embed_append]; rfl
  have hφ_len : ∀ δ, (φ δ).length = δ.length := fun δ => by
    simpa [φ] using embed_length ch [] δ
  have hφ_mem : ∀ δ : List (Fin d), δ.length ≤ R → φ δ ∈ T.S := by
    intro δ
    induction δ using List.reverseRecOn with
    | nil => intro _; exact hcut.root_mem
    | append_singleton δ' j ih =>
      intro hlen
      have hlen' : δ'.length < R := by simp at hlen; omega
      have hδ'S : φ δ' ∈ T.S := ih (by omega)
      have hcard := hU_card (φ δ') hδ'S (by rwa [hφ_len])
      rw [hφ_snoc]
      exact (mem_filter.1 (hch_mem (φ δ') hcard j)).2
  set u₂ := SCRP.parOcc (lamc d) (fun i : Fin (d + 1) => SCHeat.occMsg Spin lamT [i]) with hu₂_def
  let q : List (Fin d) → ℝ := fun δ => if δ = [] then u₂ else SCHeat.occMsg Spin lamT (φ δ)
  have hprod_eq : ∀ δ : List (Fin d), δ.length < R →
      ∏ i : Fin (d + 1), (1 - SCHeat.occMsg Spin lamT (φ δ ++ [i])) =
        ∏ j : Fin d, (1 - q (δ ++ [j])) := by
    intro δ hlen
    have hδS : φ δ ∈ T.S := hφ_mem δ (by omega)
    have hcard : (U (φ δ)).card = d := hU_card (φ δ) hδS (by rwa [hφ_len])
    have h1 : ∏ i : Fin (d + 1), (1 - SCHeat.occMsg Spin lamT (φ δ ++ [i])) =
        ∏ i ∈ U (φ δ), (1 - SCHeat.occMsg Spin lamT (φ δ ++ [i])) := by
      refine (prod_subset (subset_univ (U (φ δ))) fun i _ hi => ?_).symm
      have hnotS : φ δ ++ [i] ∉ T.S := by
        simpa [U] using hi
      have hnotPin : φ δ ++ [i] ∉ Spin := fun h => hnotS (mem_filter.1 h).1
      rw [SCHeat.tree_rec Spin lamT (fun v _ => hlamT0 v) (φ δ ++ [i]), if_neg hnotPin, sub_zero]
    rw [h1]
    refine (prod_bij (fun j _ => ch (φ δ) j) (fun j _ => hch_mem (φ δ) hcard j)
      (fun j₁ _ j₂ _ h => hch_inj (φ δ) hcard h)
      (fun i hi => by obtain ⟨j, rfl⟩ := hch_surj (φ δ) hcard i hi; exact ⟨j, mem_univ j, rfl⟩)
      fun j _ => ?_).symm
    have hne : δ ++ [j] ≠ [] := by simp
    simp only [q, if_neg hne, hφ_snoc]
  have hq : SCAng.IsCritOccTree d R q := by
    refine ⟨fun δ hlen => ?_, fun δ hlen => ?_, fun δ hlen => ?_⟩
    · have hp := hprod_eq δ hlen
      by_cases hδ0 : δ = []
      · subst hδ0
        change u₂ = SCAng.fwdV (lamc d) (fun j => q ([] ++ [j]))
        rw [hu₂_def]
        unfold SCRP.parOcc SCAng.fwdV
        rw [← hp]
        simp [hφ_nil]
      · have hδS : φ δ ∈ T.S := hφ_mem δ (by omega)
        have hδPin : φ δ ∈ Spin := hmem_pin (φ δ) hδS (by rwa [hφ_len])
        have hφne : φ δ ≠ [] := by
          intro h
          have := hφ_len δ
          rw [h] at this
          exact hδ0 (List.eq_nil_of_length_eq_zero this.symm)
        have hlam_eq : lamT (φ δ) = lamc d := hlam_strict (φ δ) hδS hφne
        simp only [q, if_neg hδ0]
        rw [SCHeat.tree_rec Spin lamT (fun v _ => hlamT0 v) (φ δ), if_pos hδPin, hlam_eq]
        unfold SCRP.parOcc SCAng.fwdV
        rw [hp]
    · have hne : δ ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
      simp only [q, if_neg hne]
      exact (occMsg_bounds Spin hlamT0 (φ δ)).1
    · have hne : δ ≠ [] := by intro h; rw [h] at hlen; simp at hlen; omega
      simp only [q, if_neg hne]
      exact (occMsg_bounds Spin hlamT0 (φ δ)).2
  have hmem := SCAng.sand_mem hd hR hq
  have hfix := SCAng.sand_fixed hd hR
  have hq0 : q [] = u₂ := by simp [q]
  rw [hq0] at hmem
  rw [← one_div]
  exact (abs_sub_le_of_mem_uIcc hmem hfix).trans (hCw R hR)

end p8_ext_aux

/-- **[P8-EXT]**. `proof/cuts.md:84`. -/
theorem p8_ext_proof {d : ℕ} (hd : 2 ≤ d) (h7 : P7Stmt d) (h6 : P6Stmt d) (hm : CutMarkovStmt d) :
    P8ExtStmt d := by
  obtain ⟨C7, hC7, hP7⟩ := h7
  obtain ⟨C6, hC6, hP6⟩ := h6
  obtain ⟨Cw, hCw0, hCw⟩ := SCAng.sand_width hd
  intro lamLo hlo L K C
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
  have hlc0 : 0 < lamc d := lamc_pos hd
  set N0 : ℕ := 2 * C + 10 with hN0_def
  set A1 : ℝ := C7 * (1 + Real.sqrt (640000 * C6 * (d : ℝ))) with hA1_def
  set C' : ℝ := max (Real.sqrt (N0 : ℝ)) ((1 + lamc d) ^ 2 * (A1 + 2 * Cw)) with hC'_def
  have hC'0 : 0 ≤ C' := le_trans (Real.sqrt_nonneg _) (le_max_left _ _)
  refine ⟨C', hC'0, fun V _ _ G _ hdeg P hP hPne par hpar W hW0 hWext lam hlam x a hx hpiv
      hlamx T hadm hint σ => ?_⟩
  set n := rx G d W x with hn_def
  have hsn : 0 < Real.sqrt (1 + (n : ℝ)) := Real.sqrt_pos.2 (by positivity)
  -- Nonnegativity and upper bound of `lam`
  have hlam_bounds : ∀ v, 0 ≤ lam v ∧ lam v ≤ lamc d := by
    intro v
    by_cases hvP : v ∈ P.toFinset
    · rw [hlam.1 v hvP]; exact ⟨le_rfl, hlc0.le⟩
    · by_cases hvX : v ∈ exRoots G P
      · rcases hlam.2.1 v hvX with h0 | ⟨h1, h2⟩
        · rw [h0]; exact ⟨le_rfl, hlc0.le⟩
        · exact ⟨le_trans hlo.le h1, h2⟩
      · rw [hlam.2.2 v hvP hvX]; exact ⟨hlc0.le, le_rfl⟩
  have hlam0 : ∀ v, 0 ≤ lam v := fun v => (hlam_bounds v).1
  -- Bounded `n < N0`: use `|Mcut| ≤ 1`
  by_cases hn_small : n < N0
  · have h1 := p8_ext_aux.abs_mcut_le_one G hlam0 x T σ
    have hle : 1 + (n : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast (show 1 + n ≤ N0 by omega)
    have hsq : Real.sqrt (1 + (n : ℝ)) ≤ Real.sqrt (N0 : ℝ) := Real.sqrt_le_sqrt hle
    have hleC : Real.sqrt (1 + (n : ℝ)) ≤ C' := hsq.trans (le_max_left _ _)
    calc |Mcut (SCProb.hcMu G lam) T
            (fun τ => Ex (SCProb.hcMu G lam) (occB x) - occB x τ) σ|
        ≤ 1 := h1
      _ = Real.sqrt (1 + (n : ℝ)) / Real.sqrt (1 + (n : ℝ)) := (div_self hsn.ne').symm
      _ ≤ C' / Real.sqrt (1 + (n : ℝ)) := div_le_div_of_nonneg_right hleC hsn.le
  -- Large `n ≥ N0`: check null boundary fiber
  have hn_ge : N0 ≤ n := Nat.le_of_not_lt hn_small
  set Dσ := ∑ τ, if (∀ z ∈ bdry d T, τ z = σ z) then SCProb.hcMu G lam τ else 0 with hDσ_def
  obtain ⟨hμ0, _⟩ := SCProb.hcMu_prob G lam hlam0
  have hDσ0 : 0 ≤ Dσ := sum_nonneg fun τ _ => by split_ifs; exacts [hμ0 τ, le_rfl]
  by_cases hDσz : Dσ = 0
  · have hzero : Mcut (SCProb.hcMu G lam) T
        (fun τ => Ex (SCProb.hcMu G lam) (occB x) - occB x τ) σ = 0 := by
      unfold Mcut condE
      rw [show (∑ τ, if (∀ z ∈ bdry d T, τ z = σ z) then SCProb.hcMu G lam τ else 0) = 0 from hDσz,
        div_zero]
    rw [hzero, abs_zero]
    exact div_nonneg hC'0 hsn.le
  have hDσ_pos : 0 < Dσ := lt_of_le_of_ne hDσ0 (Ne.symm hDσz)
  -- Pivot properties: `a ∈ P.toFinset`, `G.Adj x a`, `lam a = 0`
  have ha_piv : a ∈ pivots G P x := by rw [hpiv]; exact mem_singleton_self a
  have haP : a ∈ P.toFinset := (mem_filter.1 ha_piv).1
  have hxa : G.Adj x a := (mem_filter.1 ha_piv).2
  have hax : G.Adj a x := hxa.symm
  have hlama : lam a = 0 := hlam.1 a haP
  have hx_mem_U : x ∈ (univ.erase a : Finset V) :=
    mem_erase.2 ⟨G.ne_of_adj hxa, mem_univ x⟩
  -- Strict interior has critical activity
  have hlam_strict : ∀ γ ∈ T.S, γ ≠ [] → lam (T.lab γ) = lamc d := by
    intro γ hγ hne
    have hnot := hint γ hγ hne
    rw [mem_union, not_or] at hnot
    exact hlam.2.2 (T.lab γ) hnot.1 hnot.2
  -- Spatial Markov bridge `CutMarkovStmt`
  have hlam_int : ∀ γ ∈ T.S, 0 < lam (T.lab γ) := by
    intro γ hγ
    by_cases hne : γ = []
    · subst hne; rwa [hadm.cut.root_lab]
    · rw [hlam_strict γ hγ hne]; exact hlc0
  set px := Ex (SCProb.hcMu G lam) (occB x) with hpx_def
  have hobs_eq : rowObs T px (-1) (fun _ => 0) = fun τ => px - occB x τ := by
    funext τ
    simp [rowObs, hadm.cut.root_lab]
    ring
  have hmarkov := hm V G lam hlam0 x (some a) T hadm.cut hlam_int
    (fun b hb => by cases hb; exact hlama) px (-1) (fun _ => 0)
    (fun k hk => absurd rfl hk) σ hDσ_pos
  rw [hobs_eq] at hmarkov
  set Spin := SCHeat.pinS T.S T.P T.lab σ with hSpin_def
  set lamT : List (Fin (d + 1)) → ℝ := fun γ => lam (T.lab γ) with hlamT_def
  have hpred_eq : SCHeat.predObs T.S T.P T.lab lamT σ (-1) (fun _ => 0) =
      -SCHeat.occMsg Spin lamT [] := by
    unfold SCHeat.predObs
    rw [SCHeat.hcE_linObs, SCHeat.occMsg_nil]
    simp [hSpin_def]
  rw [hpred_eq] at hmarkov
  -- Bounds on `Vc G d W x` and leaf depth lower bound `M = (n - (C + 1)) / 2`, `R = M - 1`
  obtain ⟨hVpos, hV1⟩ := p8_ext_aux.Vc_pos_and_le_one hd G hdeg hW0 x
  obtain ⟨hP_lb, hS_lb⟩ := p8_ext_aux.leaf_depth_lb hd hVpos hV1 hadm
  set M := (n - (C + 1)) / 2 with hM_def
  set R := M - 1 with hR_def
  have hR1 : 1 ≤ R := by omega
  have hRM : R + 1 = M := by omega
  have hn_le_4R : 1 + n ≤ 4 * R := by omega
  -- Part (2): critical tree comparison on the pinned tree
  obtain ⟨hroot_pin, htree_near⟩ := p8_ext_aux.tree_crit_near hd hdeg hxa hlam0 hadm.cut
    hlam_strict hR1 (by rwa [hRM]) (by rwa [hRM]) σ hCw
  have hocc_root : SCHeat.occMsg Spin lamT [] =
      SCRP.parOcc (lam x) (fun i : Fin (d + 1) => SCHeat.occMsg Spin lamT [i]) := by
    rw [SCHeat.tree_rec Spin lamT (fun v _ => hlam0 (T.lab v)) [], if_pos hroot_pin]
    simp [hlamT_def, hadm.cut.root_lab]
  set r₂ := ∏ i : Fin (d + 1), (1 - SCHeat.occMsg Spin lamT [i]) with hr₂_def
  have hr₂_bounds : 0 ≤ r₂ ∧ r₂ ≤ 1 := by
    have hb : ∀ i : Fin (d + 1),
        0 ≤ 1 - SCHeat.occMsg Spin lamT [i] ∧ 1 - SCHeat.occMsg Spin lamT [i] ≤ 1 := fun i => by
      have := p8_ext_aux.occMsg_bounds Spin (fun v => hlam0 (T.lab v)) [i]
      exact ⟨by linarith, by linarith⟩
    exact ⟨prod_nonneg fun i _ => (hb i).1,
      prod_le_one₀ (fun i _ => (hb i).1) fun i _ => (hb i).2⟩
  set u₂ := lamc d * r₂ / (1 + lamc d * r₂) with hu₂_def
  have hpart2 : |u₂ - (d : ℝ)⁻¹| ≤ 2 * Cw / Real.sqrt (1 + (n : ℝ)) := by
    have h4R : Real.sqrt (1 + (n : ℝ)) ≤ 2 * Real.sqrt (R : ℝ) := by
      have hcast : 1 + (n : ℝ) ≤ 4 * (R : ℝ) := by exact_mod_cast hn_le_4R
      calc Real.sqrt (1 + (n : ℝ)) ≤ Real.sqrt (4 * (R : ℝ)) := Real.sqrt_le_sqrt hcast
        _ = 2 * Real.sqrt (R : ℝ) := by
          rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
            show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    have hsR : 0 < Real.sqrt (R : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hR1)
    calc |u₂ - (d : ℝ)⁻¹| ≤ Cw / Real.sqrt (R : ℝ) := htree_near
      _ ≤ 2 * Cw / Real.sqrt (1 + (n : ℝ)) := by
        rw [div_le_div_iff₀ hsR hsn]
        nlinarith [hCw0]
  -- Part (1): graph occupancy via `P7Stmt` + `P6Stmt` at `J = n + 1`
  have hpx_eq : px = SCClock.hcOcc G lam (univ.erase a) x :=
    p8_ext_aux.ex_hcMu_occB_eq_hcOcc G lam hlama x
  obtain ⟨r₁, hr₁0, hr₁1, hocc_lam, hocc_lam'⟩ :=
    p8_ext_aux.hcOcc_odds_rep G hlam0 hx_mem_U hlc0.le
  set lam' := Function.update lam x (lamc d) with hlam'_def
  set u₁ := lamc d * r₁ / (1 + lamc d * r₁) with hu₁_def
  have hlam'_bounds : ∀ v, 0 ≤ lam' v ∧ lam' v ≤ lamc d := fun v => by
    by_cases hv : v = x
    · simp [hlam'_def, hv, hlc0.le]
    · simp [hlam'_def, hv, hlam_bounds v]
  have hlam'_off : ∀ v, v ∉ P.toFinset ∪ exRoots G P → lam' v = lamc d := by
    intro v hv
    rw [mem_union, not_or] at hv
    by_cases hvx : v = x
    · simp [hlam'_def, hvx]
    · simp [hlam'_def, hvx, hlam.2.2 v hv.1 hv.2]
  have h7_inst := hP7 V G hdeg lam' (P.toFinset ∪ exRoots G P) hlam'_bounds hlam'_off a x (n + 1)
    hax (by simp [hlam'_def]) (by omega)
  rw [hocc_lam'] at h7_inst
  have hbext_eq : bExt G d P x (n + 1 + 4) = bPlus G d (P.toFinset ∪ exRoots G P) a x (n + 1 + 4) := by
    unfold bExt
    rw [hpiv]
    simp
  have h6_inst := (hP6 V G hdeg).2.2 P par L W hW0 hWext x hx (n + 1 + 4)
  rw [hbext_eq] at h6_inst
  have hV_up : Vc G d W x ≤ (d : ℝ) * ((d : ℝ)⁻¹) ^ n := N.rIdx_upper hd hVpos hV1
  have hb_bound : bPlus G d (P.toFinset ∪ exRoots G P) a x (n + 1 + 4) ≤
      (640000 * C6 * (d : ℝ)) / (1 + (n : ℝ)) := by
    have hpow : (1 + (n : ℝ)) * (1 + ((n + 1 + 4 : ℕ) : ℝ)) ^ 6 ≤ 640000 * (d : ℝ) ^ n := by
      have hnat : (1 + n) * (n + 6) ^ 6 ≤ 640000 * d ^ n := by
        have h1 : (1 + n) * (n + 6) ^ 6 ≤ (n + 6) ^ 7 := by
          have : 1 + n ≤ n + 6 := by omega
          calc (1 + n) * (n + 6) ^ 6 ≤ (n + 6) * (n + 6) ^ 6 := Nat.mul_le_mul_right _ this
            _ = (n + 6) ^ 7 := by ring
        have h2 : (n + 6) ^ 7 ≤ 10000 * 2 ^ (n + 6) := p8_ext_aux.pow7_le_two_pow (n + 6)
        have h3 : 2 ^ n ≤ d ^ n := Nat.pow_le_pow_left hd n
        calc (1 + n) * (n + 6) ^ 6 ≤ 10000 * 2 ^ (n + 6) := h1.trans h2
          _ = 640000 * 2 ^ n := by rw [pow_add]; ring
          _ ≤ 640000 * d ^ n := Nat.mul_le_mul_left 640000 h3
      have hcast : (1 + (n : ℝ)) * (1 + ((n + 1 + 4 : ℕ) : ℝ)) ^ 6 =
          (((1 + n) * (n + 6) ^ 6 : ℕ) : ℝ) := by push_cast; ring
      rw [hcast]
      exact_mod_cast hnat
    have hd_pow_pos : 0 < (d : ℝ) ^ n := pow_pos hd0 n
    have h1n_pos : 0 < 1 + (n : ℝ) := by positivity
    have hfrac : (1 + ((n + 1 + 4 : ℕ) : ℝ)) ^ 6 * ((d : ℝ)⁻¹) ^ n ≤
        640000 / (1 + (n : ℝ)) := by
      rw [inv_pow, ← div_eq_mul_inv, div_le_div_iff₀ hd_pow_pos h1n_pos]
      linarith
    calc bPlus G d (P.toFinset ∪ exRoots G P) a x (n + 1 + 4)
        ≤ C6 * (1 + ((n + 1 + 4 : ℕ) : ℝ)) ^ 6 * Vc G d W x := h6_inst
      _ ≤ C6 * (1 + ((n + 1 + 4 : ℕ) : ℝ)) ^ 6 * ((d : ℝ) * ((d : ℝ)⁻¹) ^ n) :=
          mul_le_mul_of_nonneg_left hV_up (by positivity)
      _ = (C6 * (d : ℝ)) * ((1 + ((n + 1 + 4 : ℕ) : ℝ)) ^ 6 * ((d : ℝ)⁻¹) ^ n) := by ring
      _ ≤ (C6 * (d : ℝ)) * (640000 / (1 + (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ = (640000 * C6 * (d : ℝ)) / (1 + (n : ℝ)) := by ring
  have hpart1 : |u₁ - (d : ℝ)⁻¹| ≤ A1 / Real.sqrt (1 + (n : ℝ)) := by
    have hsqrt_b : Real.sqrt (bPlus G d (P.toFinset ∪ exRoots G P) a x (n + 1 + 4)) ≤
        Real.sqrt (640000 * C6 * (d : ℝ)) / Real.sqrt (1 + (n : ℝ)) := by
      calc Real.sqrt (bPlus G d (P.toFinset ∪ exRoots G P) a x (n + 1 + 4))
          ≤ Real.sqrt ((640000 * C6 * (d : ℝ)) / (1 + (n : ℝ))) := Real.sqrt_le_sqrt hb_bound
        _ = Real.sqrt (640000 * C6 * (d : ℝ)) / Real.sqrt (1 + (n : ℝ)) :=
            Real.sqrt_div (by positivity) _
    have hcast_n : ((n + 1 : ℕ) : ℝ) = 1 + (n : ℝ) := by push_cast; ring
    rw [hcast_n] at h7_inst
    calc |u₁ - (d : ℝ)⁻¹|
        ≤ C7 * (1 / Real.sqrt (1 + (n : ℝ)) +
            Real.sqrt (bPlus G d (P.toFinset ∪ exRoots G P) a x (n + 1 + 4))) := h7_inst
      _ ≤ C7 * (1 / Real.sqrt (1 + (n : ℝ)) +
            Real.sqrt (640000 * C6 * (d : ℝ)) / Real.sqrt (1 + (n : ℝ))) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl hsqrt_b) hC7
      _ = A1 / Real.sqrt (1 + (n : ℝ)) := by rw [hA1_def]; ring
  -- Combine via the Lipschitz odds map
  have hmarkov_eq : Mcut (SCProb.hcMu G lam) T (fun τ => px - occB x τ) σ =
      lam x * r₁ / (1 + lam x * r₁) - lam x * r₂ / (1 + lam x * r₂) := by
    rw [hmarkov, hpx_eq, hocc_lam, hocc_root]
    unfold SCRP.parOcc
    rw [← hr₂_def]
    ring
  rw [hmarkov_eq]
  have hu12 : |u₁ - u₂| ≤ (A1 + 2 * Cw) / Real.sqrt (1 + (n : ℝ)) := by
    calc |u₁ - u₂| ≤ |u₁ - (d : ℝ)⁻¹| + |(d : ℝ)⁻¹ - u₂| := abs_sub_le u₁ (d : ℝ)⁻¹ u₂
      _ = |u₁ - (d : ℝ)⁻¹| + |u₂ - (d : ℝ)⁻¹| := by rw [abs_sub_comm (d : ℝ)⁻¹ u₂]
      _ ≤ A1 / Real.sqrt (1 + (n : ℝ)) + 2 * Cw / Real.sqrt (1 + (n : ℝ)) :=
          add_le_add hpart1 hpart2
      _ = (A1 + 2 * Cw) / Real.sqrt (1 + (n : ℝ)) := by ring
  calc |lam x * r₁ / (1 + lam x * r₁) - lam x * r₂ / (1 + lam x * r₂)|
      ≤ (1 + lamc d) ^ 2 * |u₁ - u₂| :=
        p8_ext_aux.odds_lip hlamx.le (hlam_bounds x).2 hr₁0 hr₁1 hr₂_bounds.1 hr₂_bounds.2
    _ ≤ (1 + lamc d) ^ 2 * ((A1 + 2 * Cw) / Real.sqrt (1 + (n : ℝ))) :=
        mul_le_mul_of_nonneg_left hu12 (sq_nonneg _)
    _ = ((1 + lamc d) ^ 2 * (A1 + 2 * Cw)) / Real.sqrt (1 + (n : ℝ)) := by ring
    _ ≤ C' / Real.sqrt (1 + (n : ℝ)) :=
        div_le_div_of_nonneg_right (le_max_right _ _) hsn.le

end CritFPTAS.SCCutsPre.N

#print axioms CritFPTAS.SCCutsPre.N.p8_ext_proof
