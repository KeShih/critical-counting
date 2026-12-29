import CritFPTAS.CA1V2_P16_alt_agy_DeepTree
import CritFPTAS.CA1V2_P16_alt_agyR2_Rows

/-!
# CA-1 v2, P16 (`altAgy`). Shifted `(U6)` Difference Bound for `.stop` Rows (`U6Diff`)

Proves the exact `(U6)` perturbation bound on `SampleGood` for every physical non-`stat` row `i`
and truncation depth `r ≥ SCStops.Ng L₀.M (D4.firstLevel L₀) g`:
1. **`sandI_inBall`**, **`divStep_abs_le`**, **`divStep_diff_le`**: polydisc contraction and
   Lipschitz stability of the 1-step divided-difference factor `δ_k` from `SC.Proj.k4_divdiff`.
2. **`tvO_diff_chain_le`**, **`sum_tvO_diff_chain_le`**, **`divdiff_diff_le`**: perturbation of
   the hatted chain values `tvO` and of `(tv [] - tvO a pN [])` with full `d^{-(1 - epsZ8/2) * |a|}` decay.
3. **`bA_abs_and_diff_le`** and **`k3Q_diff_le`**: perturbation of the block transfers `bA` and
   product `k3Q` via `Z4Disk.blkA_ball_bounds` + `Z4Disk.fullV_lip_ball` + `Z4Core.blkA_neutral_le_dpow`.
4. **`u6_diff_bound` (`(U6)`)**: for arbitrary `hd : 2 ≤ d`, on `SampleGood`,
   `‖D8.link ... r - D8.link ... (r + 1)‖ ≤ C_u6 hd ε h * thetaR2 hd ε ^ g * Δ_obs(g)`.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.altAgy

open Finset AH SCB25 ReadoutAsm CA2 SC.Phi D4 P16 ConcreteD
open SC.Proj SCShort SCCutsPre SCLevels CompT11 Probe2Layout Probe2Layout.PTree
open CritFPTAS.CA1V2J.P16.altAgyR2

set_option maxHeartbeats 800000
set_option maxRecDepth 4096

/-! ## 1. Polydisc ball membership, divided-difference stability, and rate conversion -/

section DivDiffBall

variable {n : ℕ}

lemma sandI_inBall (hd : 2 ≤ n + 1) (ε : ℝ) (h : 0 < ε) {y : ℝ}
    (hy : y ∈ SCAng.sandI (n + 1) (ConcreteCA1.L.bblkT (n + 1) (D0.small hd ε))) :
    InBall n (4 * D0.small hd ε) (y : ℂ) := by
  have hd0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  have hw := sandI_width_of_k5_chain hd ε h y hy
  unfold InBall pN
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, le_div_iff₀ hd0, mul_comm]
  exact hw

lemma four_small_le_100 (hd : 2 ≤ n + 1) (ε : ℝ) (h : 0 < ε) :
    4 * D0.small hd ε ≤ 1 / 100 := by
  have h5 := five_small_le hd ε
  have h0 := (D0.small_pos hd h).le
  linarith only [h5, h0]

lemma inBall_mem_Icc (hd : 2 ≤ n + 1) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 100) {y : ℝ}
    (hy : InBall n r (y : ℂ)) : 0 ≤ y ∧ y ≤ 1 := by
  have hd2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith only [hd2]
  unfold InBall pN at hy
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_le] at hy
  have hinv : r / ((n + 1 : ℕ) : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) :=
    div_le_div_of_nonneg_right (by linarith only [hr]) hd0.le
  have hp1 : 1 / ((n + 1 : ℕ) : ℝ) ≤ 1 / 2 := by
    rw [div_le_div_iff₀ hd0 (by norm_num)]; linarith only [hd2]
  constructor <;> linarith only [hy.1, hy.2, hinv, hp1, hr0]

/-- One step factor of `SC.Proj.k4_divdiff`. -/
def divStep (n : ℕ) (q : Fin (n + 1) → ℝ) (j : Fin (n + 1)) (u v : ℝ) : ℝ :=
  let c := lamc (n + 1) * ∏ i ∈ univ.erase j, (1 - q i)
  (-c) / ((1 + c * (1 - u)) * (1 + c * (1 - v)))

private lemma lamc_one_sub_pN_pow (hd : 2 ≤ n + 1) :
    lamc (n + 1) * (1 - pN n) ^ (n + 1) = 1 / (((n + 1 : ℕ) : ℝ) - 1) := by
  have hd2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  have hd0 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by linarith only [hd2]
  have hd1 : ((n + 1 : ℕ) : ℝ) - 1 ≠ 0 := by linarith only [hd2]
  have hfix := SCAng.fwd_fixed hd
  unfold SCAng.fwd at hfix
  set P := lamc (n + 1) * (1 - pN n) ^ (n + 1)
  have h1p : 0 ≤ 1 - pN n := by
    unfold pN; rw [sub_nonneg, div_le_one (by linarith only [hd2])]; linarith only [hd2]
  have hP0 : 0 ≤ P := mul_nonneg (lamc_pos hd).le (pow_nonneg h1p _)
  have h1 : P = (1 / ((n + 1 : ℕ) : ℝ)) * (1 + P) := (div_eq_iff (by linarith only [hP0])).mp hfix
  have h2 : P * (((n + 1 : ℕ) : ℝ) - 1) = 1 := by
    have := congrArg (· * ((n + 1 : ℕ) : ℝ)) h1
    field_simp [hd0] at this
    linarith only [this]
  exact (eq_div_iff hd1).mpr h2

private lemma lamc_side_prod_le (hd : 2 ≤ n + 1) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 100)
    (q : Fin (n + 1) → ℝ) (j : Fin (n + 1)) (hq : ∀ i ∈ univ.erase j, InBall n r (q i : ℂ)) :
    let c := lamc (n + 1) * ∏ i ∈ univ.erase j, (1 - q i)
    0 ≤ c ∧ c ≤ (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) ^ 2) * Real.exp r ∧ c ≤ 4 := by
  dsimp only
  have hd2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith only [hd2]
  have hd1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) - 1 := by linarith only [hd2]
  have h1p : 1 - pN n = (((n + 1 : ℕ) : ℝ) - 1) / ((n + 1 : ℕ) : ℝ) := by
    unfold pN; field_simp [hd0.ne']
  have h1p_pos : 0 < 1 - pN n := by rw [h1p]; exact div_pos hd1 hd0
  have hnn : 0 ≤ lamc (n + 1) * ∏ i ∈ univ.erase j, (1 - q i) :=
    mul_nonneg (lamc_pos hd).le (prod_nonneg fun i hi => by
      have := (inBall_mem_Icc hd hr0 hr (hq i hi)).2; linarith only [this])
  let δ : Fin (n + 1) → ℝ := fun i => (pN n - q i) / (1 - pN n)
  have hδ_le : ∀ i ∈ univ.erase j, |δ i| ≤ r / (((n + 1 : ℕ) : ℝ) - 1) := fun i hi => by
    have hqi := hq i hi
    unfold InBall at hqi
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at hqi
    unfold δ
    rw [abs_div, abs_of_pos h1p_pos]
    calc |pN n - q i| / (1 - pN n)
        ≤ (r / ((n + 1 : ℕ) : ℝ)) / ((((n + 1 : ℕ) : ℝ) - 1) / ((n + 1 : ℕ) : ℝ)) := by
          rw [← h1p]; exact div_le_div_of_nonneg_right hqi h1p_pos.le
      _ = r / (((n + 1 : ℕ) : ℝ) - 1) := by field_simp [hd0.ne', hd1.ne']
  have hfac : ∀ i, 1 - q i = (1 - pN n) * (1 + δ i) := fun i => by
    unfold δ; field_simp [h1p_pos.ne']; ring
  have hcard : (univ.erase j : Finset (Fin (n + 1))).card = n := by
    simp [card_erase_of_mem (mem_univ j)]
  have hnum : lamc (n + 1) * (1 - pN n) ^ n = ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) ^ 2 := by
    have hlm := lamc_one_sub_pN_pow hd
    rw [pow_succ, ← mul_assoc] at hlm
    have hstep := eq_div_of_mul_eq h1p_pos.ne' hlm
    rw [hstep, h1p]; field_simp [hd0.ne', hd1.ne']
  have hprod_eq : lamc (n + 1) * ∏ i ∈ univ.erase j, (1 - q i) =
      (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) ^ 2) * ∏ i ∈ univ.erase j, (1 + δ i) := by
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, hcard]
    rw [← mul_assoc, hnum]
  have hprod_le : ∏ i ∈ univ.erase j, (1 + δ i) ≤ Real.exp r := by
    calc ∏ i ∈ univ.erase j, (1 + δ i)
        ≤ ∏ i ∈ univ.erase j, (1 + |δ i|) :=
          prod_le_prod₀ (fun i hi => by
            have := hδ_le i hi
            have hr1 : r / (((n + 1 : ℕ) : ℝ) - 1) ≤ 1 := by
              rw [div_le_one hd1]; linarith only [hd2, hr]
            linarith only [(abs_le.mp this).1, hr1])
            (fun i _ => by linarith only [le_abs_self (δ i)])
      _ ≤ Real.exp (∑ i ∈ univ.erase j, |δ i|) :=
          Real.prod_one_add_le_exp_sum _ fun _ => abs_nonneg _
      _ ≤ Real.exp r := Real.exp_le_exp.mpr <| by
          calc ∑ i ∈ univ.erase j, |δ i|
              ≤ ∑ _i ∈ univ.erase j, (r / (((n + 1 : ℕ) : ℝ) - 1)) := sum_le_sum hδ_le
            _ = (n : ℝ) * (r / (((n + 1 : ℕ) : ℝ) - 1)) := by rw [sum_const, hcard, nsmul_eq_mul]
            _ = r := by
                have hn : (n : ℝ) = ((n + 1 : ℕ) : ℝ) - 1 := by push_cast; ring
                rw [hn, mul_div_cancel₀ _ hd1.ne']
  have hup : lamc (n + 1) * ∏ i ∈ univ.erase j, (1 - q i) ≤
      (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) ^ 2) * Real.exp r := by
    rw [hprod_eq]
    exact mul_le_mul_of_nonneg_left hprod_le (div_nonneg hd0.le (sq_nonneg _))
  have h4 : (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) ^ 2) * Real.exp r ≤ 4 := by
    have hfrac : ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) ^ 2 ≤ 2 := by
      rw [div_le_iff₀ (sq_pos_of_pos hd1)]
      nlinarith only [hd2]
    have hexp2 : Real.exp r ≤ 2 := by
      have h1 : r ≤ 1 := by linarith only [hr]
      have h2 := Real.exp_bound (x := r) (n := 1) (by rw [abs_of_nonneg hr0]; exact h1) (by decide)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        pow_zero, pow_one, zero_add, Nat.cast_one, div_one, abs_of_nonneg hr0,
        Nat.succ_eq_add_one] at h2
      norm_num at h2
      rw [abs_le] at h2
      linarith only [h2.2, hr]
    calc (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) ^ 2) * Real.exp r
        ≤ 2 * 2 := mul_le_mul hfrac hexp2 (Real.exp_pos _).le (by norm_num)
      _ = 4 := by norm_num
  exact ⟨hnn, hup, hup.trans h4⟩

lemma divStep_abs_le (hd : 2 ≤ n + 1) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 100)
    (q : Fin (n + 1) → ℝ) (j : Fin (n + 1)) (u v : ℝ)
    (hq : ∀ i ∈ univ.erase j, InBall n r (q i : ℂ))
    (hu : InBall n r (u : ℂ)) (hv : InBall n r (v : ℂ)) :
    |divStep n q j u v| ≤ Real.exp (6 * r) / ((n + 1 : ℕ) : ℝ) := by
  have hd2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith only [hd2]
  have hd1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) - 1 := by linarith only [hd2]
  have h1p : 1 - pN n = (((n + 1 : ℕ) : ℝ) - 1) / ((n + 1 : ℕ) : ℝ) := by
    unfold pN; field_simp [hd0.ne']
  have h1p_pos : 0 < 1 - pN n := by rw [h1p]; exact div_pos hd1 hd0
  obtain ⟨hc0, hcup, _⟩ := lamc_side_prod_le hd hr0 hr q j hq
  let c := lamc (n + 1) * ∏ i ∈ univ.erase j, (1 - q i)
  have hden_lo : ∀ w : ℝ, InBall n r (w : ℂ) →
      ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) * (1 - 2 * r) ≤ 1 + c * (1 - w) := by
    intro w hw
    let f : Fin (n + 1) → ℝ := Function.update q j w
    have hf : ∀ i, InBall n r (f i : ℂ) := fun i => by
      unfold f; by_cases hij : i = j
      · subst hij; simpa using hw
      · simp [hij]; exact hq i (mem_erase.mpr ⟨hij, mem_univ i⟩)
    have hprod_f : c * (1 - w) = lamc (n + 1) * ∏ i, (1 - f i) := by
      rw [← mul_prod_erase univ (fun i => 1 - f i) (mem_univ j)]
      have hfj : f j = w := by simp [f]
      have hfe : ∏ i ∈ univ.erase j, (1 - f i) = ∏ i ∈ univ.erase j, (1 - q i) :=
        prod_congr rfl fun i hi => by simp [f, ne_of_mem_erase hi]
      rw [hfj, hfe]; dsimp only [c]; ring
    let δ : Fin (n + 1) → ℝ := fun i => (pN n - f i) / (1 - pN n)
    have hδ_le : ∀ i, |δ i| ≤ r / (((n + 1 : ℕ) : ℝ) - 1) := fun i => by
      have hfi := hf i
      unfold InBall at hfi
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at hfi
      unfold δ
      rw [abs_div, abs_of_pos h1p_pos]
      calc |pN n - f i| / (1 - pN n)
          ≤ (r / ((n + 1 : ℕ) : ℝ)) / ((((n + 1 : ℕ) : ℝ) - 1) / ((n + 1 : ℕ) : ℝ)) := by
            rw [← h1p]; exact div_le_div_of_nonneg_right hfi h1p_pos.le
        _ = r / (((n + 1 : ℕ) : ℝ) - 1) := by field_simp [hd0.ne', hd1.ne']
    have hfac : ∀ i, 1 - f i = (1 - pN n) * (1 + δ i) := fun i => by
      unfold δ; field_simp [h1p_pos.ne']; ring
    have hpf : lamc (n + 1) * ∏ i, (1 - f i) =
        (1 / (((n + 1 : ℕ) : ℝ) - 1)) * ∏ i, (1 + δ i) := by
      simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, card_univ, Fintype.card_fin]
      rw [← mul_assoc, lamc_one_sub_pN_pow hd]
    have hprod_ge : 1 - 2 * r ≤ ∏ i : Fin (n + 1), (1 + δ i) := by
      have hsum : ∑ i : Fin (n + 1), |δ i| ≤ 2 * r := by
        calc ∑ i : Fin (n + 1), |δ i|
            ≤ ∑ _i : Fin (n + 1), (r / (((n + 1 : ℕ) : ℝ) - 1)) := sum_le_sum fun i _ => hδ_le i
          _ = ((n + 1 : ℕ) : ℝ) * (r / (((n + 1 : ℕ) : ℝ) - 1)) := by
              rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          _ ≤ 2 * r := by rw [mul_div_assoc', div_le_iff₀ hd1]; nlinarith only [hd2, hr0]
      have hgen : ∀ (S : Finset (Fin (n + 1))),
          1 - ∑ i ∈ S, |δ i| ≤ ∏ i ∈ S, (1 + δ i) := by
        intro S
        induction S using Finset.induction_on with
        | empty => simp
        | insert a S ha ih =>
          rw [prod_insert ha, sum_insert ha]
          have h1 : 1 - |δ a| ≤ 1 + δ a := by linarith only [(abs_le.mp (le_refl |δ a|)).1]
          have h1_nn : 0 ≤ 1 - |δ a| := by
            have := hδ_le a
            have hr1 : r / (((n + 1 : ℕ) : ℝ) - 1) ≤ 1 := by rw [div_le_one hd1]; linarith only [hd2, hr]
            linarith only [this, hr1]
          have hS_ge : 0 ≤ 1 - ∑ i ∈ S, |δ i| := by
            have hle : ∑ i ∈ S, |δ i| ≤ ∑ i : Fin (n + 1), |δ i| :=
              sum_le_sum_of_subset_of_nonneg (subset_univ S) fun _ _ _ => abs_nonneg _
            linarith only [hle, hsum, hr]
          have hmul := mul_le_mul h1 ih hS_ge (by linarith only [h1, h1_nn])
          have hquad : (1 - |δ a|) * (1 - ∑ i ∈ S, |δ i|) =
              1 - (|δ a| + ∑ i ∈ S, |δ i|) + |δ a| * ∑ i ∈ S, |δ i| := by ring
          have hprod_nn : 0 ≤ |δ a| * ∑ i ∈ S, |δ i| :=
            mul_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
          linarith only [hmul, hquad, hprod_nn]
      linarith only [hgen univ, hsum]
    rw [hprod_f, hpf]
    have hden_eq : ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) = 1 + 1 / (((n + 1 : ℕ) : ℝ) - 1) := by
      field_simp [hd1.ne']; ring
    have hmul1 : (1 / (((n + 1 : ℕ) : ℝ) - 1)) * (1 - 2 * r) ≤
        (1 / (((n + 1 : ℕ) : ℝ) - 1)) * ∏ i, (1 + δ i) :=
      mul_le_mul_of_nonneg_left hprod_ge (div_nonneg zero_le_one hd1.le)
    rw [hden_eq]
    nlinarith only [hmul1, hr0]
  have hdu := hden_lo u hu
  have hdv := hden_lo v hv
  let den0 : ℝ := ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1)
  have hden0_pos : 0 < den0 * (1 - 2 * r) := mul_pos (div_pos hd0 hd1) (by linarith only [hr])
  have hden_prod : (den0 * (1 - 2 * r)) ^ 2 ≤ (1 + c * (1 - u)) * (1 + c * (1 - v)) := by
    rw [sq]; exact mul_le_mul hdu hdv hden0_pos.le (by linarith only [hdu, hden0_pos])
  have hsq_le : ((1 - 2 * r) ^ 2)⁻¹ ≤ Real.exp (5 * r) := by
    have h1 : 1 - 4 * r ≤ (1 - 2 * r) ^ 2 := by nlinarith only [sq_nonneg r]
    have h3 : ((1 - 2 * r) ^ 2)⁻¹ ≤ (1 - 4 * r)⁻¹ := inv_anti₀ (by linarith only [hr]) h1
    have h4 : (1 - 4 * r)⁻¹ ≤ Real.exp (5 * r) := by
      rw [inv_le_iff_one_le_mul₀ (by linarith only [hr])]
      have he := Real.add_one_le_exp (5 * r)
      nlinarith only [hr0, hr, he]
    exact h3.trans h4
  unfold divStep
  dsimp only
  change |-c / ((1 + c * (1 - u)) * (1 + c * (1 - v)))| ≤ _
  rw [abs_div, abs_neg, abs_of_nonneg hc0,
    abs_of_pos (lt_of_lt_of_le (sq_pos_of_pos hden0_pos) hden_prod)]
  calc c / ((1 + c * (1 - u)) * (1 + c * (1 - v)))
      ≤ ((((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) ^ 2) * Real.exp r) /
          ((den0 * (1 - 2 * r)) ^ 2) :=
        div_le_div₀ (by positivity) hcup (sq_pos_of_pos hden0_pos) hden_prod
    _ = (Real.exp r * ((1 - 2 * r) ^ 2)⁻¹) / ((n + 1 : ℕ) : ℝ) := by
        dsimp only [den0]; field_simp [hd0.ne', hd1.ne', show 1 - 2 * r ≠ 0 by linarith only [hr]]
    _ ≤ (Real.exp r * Real.exp (5 * r)) / ((n + 1 : ℕ) : ℝ) := by gcongr
    _ = Real.exp (6 * r) / ((n + 1 : ℕ) : ℝ) := by rw [← Real.exp_add]; congr 2; ring

lemma divStep_diff_le (hd : 2 ≤ n + 1) {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 100)
    (q1 q2 : Fin (n + 1) → ℝ) (j : Fin (n + 1)) (u1 v1 u2 v2 : ℝ)
    (hq1 : ∀ i ∈ univ.erase j, InBall n r (q1 i : ℂ))
    (hq2 : ∀ i ∈ univ.erase j, InBall n r (q2 i : ℂ))
    (hu1 : InBall n r (u1 : ℂ)) (hv1 : InBall n r (v1 : ℂ))
    (hu2 : InBall n r (u2 : ℂ)) (hv2 : InBall n r (v2 : ℂ)) :
    |divStep n q1 j u1 v1 - divStep n q2 j u2 v2| ≤
      272 * (|u1 - u2| + |v1 - v2| + ∑ i ∈ univ.erase j, |q1 i - q2 i|) := by
  have hd2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith only [hd2]
  have hd1 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) - 1 := by linarith only [hd2]
  let c1 := lamc (n + 1) * ∏ i ∈ univ.erase j, (1 - q1 i)
  let c2 := lamc (n + 1) * ∏ i ∈ univ.erase j, (1 - q2 i)
  obtain ⟨hc1_0, _, hc1_4⟩ := lamc_side_prod_le hd hr0 hr q1 j hq1
  obtain ⟨hc2_0, _, hc2_4⟩ := lamc_side_prod_le hd hr0 hr q2 j hq2
  have hu1I := inBall_mem_Icc hd hr0 hr hu1
  have hv1I := inBall_mem_Icc hd hr0 hr hv1
  have hu2I := inBall_mem_Icc hd hr0 hr hu2
  have hv2I := inBall_mem_Icc hd hr0 hr hv2
  have hden : ∀ (c w : ℝ), 0 ≤ c → 0 ≤ w → w ≤ 1 → 1 ≤ 1 + c * (1 - w) := fun c w hc _ hw1 => by
    have : 0 ≤ c * (1 - w) := mul_nonneg hc (by linarith only [hw1])
    linarith only [this]
  have hd1u1 := hden c1 u1 hc1_0 hu1I.1 hu1I.2
  have hd1u2 := hden c1 u2 hc1_0 hu2I.1 hu2I.2
  have hd1v1 := hden c1 v1 hc1_0 hv1I.1 hv1I.2
  have hd1v2 := hden c1 v2 hc1_0 hv2I.1 hv2I.2
  have hd2u2 := hden c2 u2 hc2_0 hu2I.1 hu2I.2
  have hd2v2 := hden c2 v2 hc2_0 hv2I.1 hv2I.2
  -- Bound `|c1 - c2| ≤ 16 * ∑ i ∈ univ.erase j, |q1 i - q2 i|`
  have hc_diff : |c1 - c2| ≤ 16 * ∑ i ∈ univ.erase j, |q1 i - q2 i| := by
    have h1p : 1 - pN n = (((n + 1 : ℕ) : ℝ) - 1) / ((n + 1 : ℕ) : ℝ) := by
      unfold pN; field_simp [hd0.ne']
    have h1p_pos : 0 < 1 - pN n := by rw [h1p]; exact div_pos hd1 hd0
    let a1 : Fin (n + 1) → ℝ := fun i => (1 - q1 i) / (1 - pN n)
    let a2 : Fin (n + 1) → ℝ := fun i => (1 - q2 i) / (1 - pN n)
    let M : ℝ := Real.exp (r / (((n + 1 : ℕ) : ℝ) - 1))
    have hM1 : 1 ≤ M := Real.one_le_exp (div_nonneg hr0 hd1.le)
    have ha_bd : ∀ (q : Fin (n + 1) → ℝ), (∀ i ∈ univ.erase j, InBall n r (q i : ℂ)) →
        ∀ i ∈ univ.erase j, |(1 - q i) / (1 - pN n)| ≤ M := fun q hq i hi => by
      have hqi := hq i hi
      unfold InBall at hqi
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm] at hqi
      have h0 : 0 ≤ 1 - q i := by linarith only [(inBall_mem_Icc hd hr0 hr (hq i hi)).2]
      rw [abs_of_nonneg (div_nonneg h0 h1p_pos.le)]
      have hrew : (1 - q i) / (1 - pN n) = 1 + (pN n - q i) / (1 - pN n) := by
        field_simp [h1p_pos.ne']; ring
      rw [hrew]
      have hstep : (pN n - q i) / (1 - pN n) ≤ r / (((n + 1 : ℕ) : ℝ) - 1) := by
        calc (pN n - q i) / (1 - pN n) ≤ |pN n - q i| / (1 - pN n) :=
              div_le_div_of_nonneg_right (le_abs_self _) h1p_pos.le
          _ ≤ (r / ((n + 1 : ℕ) : ℝ)) / ((((n + 1 : ℕ) : ℝ) - 1) / ((n + 1 : ℕ) : ℝ)) := by
              rw [← h1p]; exact div_le_div_of_nonneg_right hqi h1p_pos.le
          _ = r / (((n + 1 : ℕ) : ℝ) - 1) := by field_simp [hd0.ne', hd1.ne']
      exact (by linarith only [hstep] : 1 + (pN n - q i) / (1 - pN n) ≤ 1 + r / (((n + 1 : ℕ) : ℝ) - 1)).trans
        (by linarith only [Real.add_one_le_exp (r / (((n + 1 : ℕ) : ℝ) - 1))])
    have hprod_sub : ∀ (S : Finset (Fin (n + 1))), S ⊆ univ.erase j →
        |∏ i ∈ S, a1 i - ∏ i ∈ S, a2 i| ≤ M ^ S.card * ∑ i ∈ S, |a1 i - a2 i| := by
      intro S
      induction S using Finset.induction_on with
      | empty => intro _; simp
      | insert x S hx ih =>
        intro hsub
        rw [prod_insert hx, prod_insert hx, card_insert_of_notMem hx, sum_insert hx]
        have hsplit : a1 x * ∏ i ∈ S, a1 i - a2 x * ∏ i ∈ S, a2 i =
            (a1 x - a2 x) * ∏ i ∈ S, a1 i + a2 x * (∏ i ∈ S, a1 i - ∏ i ∈ S, a2 i) := by ring
        rw [hsplit]
        have hp1 : |∏ i ∈ S, a1 i| ≤ M ^ S.card := by
          rw [Finset.abs_prod]
          calc ∏ i ∈ S, |a1 i| ≤ ∏ _i ∈ S, M :=
                prod_le_prod₀ (fun _ _ => abs_nonneg _) fun i hi => ha_bd q1 hq1 i (hsub (mem_insert_of_mem hi))
            _ = M ^ S.card := prod_const M
        have ha2x : |a2 x| ≤ M := ha_bd q2 hq2 x (hsub (mem_insert_self x S))
        have hih := ih (fun i hi => hsub (mem_insert_of_mem hi))
        have hM0 : 0 ≤ M := by linarith only [hM1]
        have hMs0 : 0 ≤ M ^ S.card := pow_nonneg hM0 _
        calc |(a1 x - a2 x) * ∏ i ∈ S, a1 i + a2 x * (∏ i ∈ S, a1 i - ∏ i ∈ S, a2 i)|
            ≤ |a1 x - a2 x| * |∏ i ∈ S, a1 i| + |a2 x| * |∏ i ∈ S, a1 i - ∏ i ∈ S, a2 i| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ |a1 x - a2 x| * M ^ S.card + M * (M ^ S.card * ∑ i ∈ S, |a1 i - a2 i|) :=
              add_le_add (mul_le_mul_of_nonneg_left hp1 (abs_nonneg _))
                (mul_le_mul ha2x hih (abs_nonneg _) hM0)
          _ ≤ |a1 x - a2 x| * (M * M ^ S.card) + M * (M ^ S.card * ∑ i ∈ S, |a1 i - a2 i|) := by
              have : M ^ S.card ≤ M * M ^ S.card := le_mul_of_one_le_left hMs0 hM1
              nlinarith only [this, abs_nonneg (a1 x - a2 x)]
          _ = M ^ (S.card + 1) * (|a1 x - a2 x| + ∑ i ∈ S, |a1 i - a2 i|) := by rw [pow_succ']; ring
    have hcard : (univ.erase j : Finset (Fin (n + 1))).card = n := by
      simp [card_erase_of_mem (mem_univ j)]
    have hnum : lamc (n + 1) * (1 - pN n) ^ n = ((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) ^ 2 := by
      have hlm := lamc_one_sub_pN_pow hd
      rw [pow_succ, ← mul_assoc] at hlm
      have hstep := eq_div_of_mul_eq h1p_pos.ne' hlm
      rw [hstep, h1p]; field_simp [hd0.ne', hd1.ne']
    have hrew_c : c1 - c2 = (lamc (n + 1) * (1 - pN n) ^ n) *
        (∏ i ∈ univ.erase j, a1 i - ∏ i ∈ univ.erase j, a2 i) := by
      have hf : ∀ q : Fin (n + 1) → ℝ, ∏ i ∈ univ.erase j, (1 - q i) =
          (1 - pN n) ^ n * ∏ i ∈ univ.erase j, ((1 - q i) / (1 - pN n)) := fun q => by
        have hpow_c : (1 - pN n) ^ n = ∏ _i ∈ univ.erase j, (1 - pN n) := by
          rw [Finset.prod_const, hcard]
        rw [hpow_c, ← Finset.prod_mul_distrib]
        exact prod_congr rfl fun i _ => (mul_div_cancel₀ _ h1p_pos.ne').symm
      dsimp only [c1, c2, a1, a2]
      rw [hf q1, hf q2]; ring
    have hMn : M ^ n ≤ 2 := by
      have hMeq : M ^ n = Real.exp r := by
        unfold M
        rw [← Real.exp_nat_mul]
        congr 1
        have hn : (n : ℝ) = ((n + 1 : ℕ) : ℝ) - 1 := by push_cast; ring
        rw [hn, mul_div_cancel₀ _ hd1.ne']
      rw [hMeq]
      have h2 := Real.exp_bound (x := r) (n := 1) (by rw [abs_of_nonneg hr0]; linarith only [hr]) (by decide)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        pow_zero, pow_one, zero_add, Nat.cast_one, div_one, abs_of_nonneg hr0,
        Nat.succ_eq_add_one] at h2
      norm_num at h2
      linarith only [(abs_le.mp h2).2, hr]
    have ha_diff : ∀ i, |a1 i - a2 i| = |q1 i - q2 i| / (1 - pN n) := fun i => by
      dsimp only [a1, a2]
      rw [← sub_div, abs_div, abs_of_pos h1p_pos]
      congr 1; rw [show 1 - q1 i - (1 - q2 i) = -(q1 i - q2 i) by ring, abs_neg]
    have hcoef : (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) ^ 2) * 2 / (1 - pN n) ≤ 16 := by
      rw [h1p]
      have heq : (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) ^ 2) * 2 /
            ((((n + 1 : ℕ) : ℝ) - 1) / ((n + 1 : ℕ) : ℝ)) =
          2 * (((n + 1 : ℕ) : ℝ) ^ 2 / (((n + 1 : ℕ) : ℝ) - 1) ^ 3) := by
        field_simp [hd0.ne', hd1.ne']
      rw [heq]
      have hle : ((n + 1 : ℕ) : ℝ) ^ 2 / (((n + 1 : ℕ) : ℝ) - 1) ^ 3 ≤ 8 := by
        rw [div_le_iff₀ (pow_pos hd1 3)]
        nlinarith only [hd2, sq_nonneg (((n + 1 : ℕ) : ℝ) - 2)]
      linarith only [hle]
    rw [hrew_c, hnum, abs_mul, abs_of_pos (div_pos hd0 (sq_pos_of_pos hd1))]
    have hps := hprod_sub (univ.erase j) (Subset.refl _)
    rw [hcard] at hps
    simp_rw [ha_diff, ← Finset.sum_div] at hps
    have hsum_nn : 0 ≤ ∑ i ∈ univ.erase j, |q1 i - q2 i| := sum_nonneg fun _ _ => abs_nonneg _
    calc (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) ^ 2) *
            |∏ i ∈ univ.erase j, a1 i - ∏ i ∈ univ.erase j, a2 i|
        ≤ (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) ^ 2) *
            (M ^ n * ((∑ i ∈ univ.erase j, |q1 i - q2 i|) / (1 - pN n))) :=
          mul_le_mul_of_nonneg_left hps (div_nonneg hd0.le (sq_nonneg _))
      _ ≤ (((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) ^ 2) *
            (2 * ((∑ i ∈ univ.erase j, |q1 i - q2 i|) / (1 - pN n))) := by
          gcongr
      _ = ((((n + 1 : ℕ) : ℝ) / (((n + 1 : ℕ) : ℝ) - 1) ^ 2) * 2 / (1 - pN n)) *
            ∑ i ∈ univ.erase j, |q1 i - q2 i| := by ring
      _ ≤ 16 * ∑ i ∈ univ.erase j, |q1 i - q2 i| := mul_le_mul_of_nonneg_right hcoef hsum_nn
  -- Decompose `divStep` into 3 terms (`u1 → u2`, `v1 → v2`, `c1 → c2`)
  let F : ℝ → ℝ → ℝ → ℝ := fun c u v => -c / ((1 + c * (1 - u)) * (1 + c * (1 - v)))
  have hT1 : |F c1 u1 v1 - F c1 u2 v1| ≤ 16 * |u1 - u2| := by
    have heq : F c1 u1 v1 - F c1 u2 v1 =
        -(c1 ^ 2 * (u1 - u2)) / ((1 + c1 * (1 - u1)) * (1 + c1 * (1 - u2)) * (1 + c1 * (1 - v1))) := by
      dsimp only [F]; field_simp [show 1 + c1 * (1 - u1) ≠ 0 by linarith only [hd1u1],
        show 1 + c1 * (1 - u2) ≠ 0 by linarith only [hd1u2],
        show 1 + c1 * (1 - v1) ≠ 0 by linarith only [hd1v1]]; ring
    rw [heq, abs_div, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg c1)]
    have hden1 : 1 ≤ (1 + c1 * (1 - u1)) * (1 + c1 * (1 - u2)) * (1 + c1 * (1 - v1)) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd1u1 hd1u2) hd1v1
    rw [abs_of_pos (lt_of_lt_of_le zero_lt_one hden1)]
    calc c1 ^ 2 * |u1 - u2| / ((1 + c1 * (1 - u1)) * (1 + c1 * (1 - u2)) * (1 + c1 * (1 - v1)))
        ≤ c1 ^ 2 * |u1 - u2| := div_le_self (mul_nonneg (sq_nonneg _) (abs_nonneg _)) hden1
      _ ≤ 16 * |u1 - u2| := mul_le_mul_of_nonneg_right (by nlinarith only [hc1_0, hc1_4]) (abs_nonneg _)
  have hT2 : |F c1 u2 v1 - F c1 u2 v2| ≤ 16 * |v1 - v2| := by
    have heq : F c1 u2 v1 - F c1 u2 v2 =
        -(c1 ^ 2 * (v1 - v2)) / ((1 + c1 * (1 - u2)) * (1 + c1 * (1 - v1)) * (1 + c1 * (1 - v2))) := by
      dsimp only [F]; field_simp [show 1 + c1 * (1 - u2) ≠ 0 by linarith only [hd1u2],
        show 1 + c1 * (1 - v1) ≠ 0 by linarith only [hd1v1],
        show 1 + c1 * (1 - v2) ≠ 0 by linarith only [hd1v2]]; ring
    rw [heq, abs_div, abs_neg, abs_mul, abs_of_nonneg (sq_nonneg c1)]
    have hden1 : 1 ≤ (1 + c1 * (1 - u2)) * (1 + c1 * (1 - v1)) * (1 + c1 * (1 - v2)) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd1u2 hd1v1) hd1v2
    rw [abs_of_pos (lt_of_lt_of_le zero_lt_one hden1)]
    calc c1 ^ 2 * |v1 - v2| / ((1 + c1 * (1 - u2)) * (1 + c1 * (1 - v1)) * (1 + c1 * (1 - v2)))
        ≤ c1 ^ 2 * |v1 - v2| := div_le_self (mul_nonneg (sq_nonneg _) (abs_nonneg _)) hden1
      _ ≤ 16 * |v1 - v2| := mul_le_mul_of_nonneg_right (by nlinarith only [hc1_0, hc1_4]) (abs_nonneg _)
  have hT3 : |F c1 u2 v2 - F c2 u2 v2| ≤ 272 * ∑ i ∈ univ.erase j, |q1 i - q2 i| := by
    have heq : F c1 u2 v2 - F c2 u2 v2 =
        (c2 - c1) * (1 - c1 * c2 * (1 - u2) * (1 - v2)) /
          ((1 + c1 * (1 - u2)) * (1 + c1 * (1 - v2)) * (1 + c2 * (1 - u2)) * (1 + c2 * (1 - v2))) := by
      dsimp only [F]
      have hne1 : 1 + c1 * (1 - u2) ≠ 0 := by linarith only [hd1u2]
      have hne2 : 1 + c1 * (1 - v2) ≠ 0 := by linarith only [hd1v2]
      have hne3 : 1 + c2 * (1 - u2) ≠ 0 := by linarith only [hd2u2]
      have hne4 : 1 + c2 * (1 - v2) ≠ 0 := by linarith only [hd2v2]
      rw [div_sub_div _ _ (mul_ne_zero hne1 hne2) (mul_ne_zero hne3 hne4)]
      congr 1 <;> ring
    rw [heq, abs_div, abs_mul, abs_sub_comm c2 c1]
    have hden1 : 1 ≤ (1 + c1 * (1 - u2)) * (1 + c1 * (1 - v2)) * (1 + c2 * (1 - u2)) * (1 + c2 * (1 - v2)) :=
      one_le_mul_of_one_le_of_one_le
        (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd1u2 hd1v2) hd2u2) hd2v2
    have hnum_le : |1 - c1 * c2 * (1 - u2) * (1 - v2)| ≤ 17 := by
      have h0 : 0 ≤ c1 * c2 * (1 - u2) * (1 - v2) :=
        mul_nonneg (mul_nonneg (mul_nonneg hc1_0 hc2_0) (by linarith only [hu2I.2])) (by linarith only [hv2I.2])
      have h16 : c1 * c2 * (1 - u2) * (1 - v2) ≤ 16 := by
        have hcc : c1 * c2 ≤ 16 := by nlinarith only [hc1_0, hc1_4, hc2_0, hc2_4]
        have huv : (1 - u2) * (1 - v2) ≤ 1 := by nlinarith only [hu2I.1, hu2I.2, hv2I.1, hv2I.2]
        have hcc0 : 0 ≤ c1 * c2 := mul_nonneg hc1_0 hc2_0
        have huv0 : 0 ≤ (1 - u2) * (1 - v2) := mul_nonneg (by linarith only [hu2I.2]) (by linarith only [hv2I.2])
        have hassoc : c1 * c2 * (1 - u2) * (1 - v2) = (c1 * c2) * ((1 - u2) * (1 - v2)) := by ring
        rw [hassoc]; nlinarith only [hcc, huv, hcc0, huv0]
      rw [abs_le]; constructor <;> linarith only [h0, h16]
    rw [abs_of_pos (lt_of_lt_of_le zero_lt_one hden1)]
    calc |c1 - c2| * |1 - c1 * c2 * (1 - u2) * (1 - v2)| /
            ((1 + c1 * (1 - u2)) * (1 + c1 * (1 - v2)) * (1 + c2 * (1 - u2)) * (1 + c2 * (1 - v2)))
        ≤ |c1 - c2| * |1 - c1 * c2 * (1 - u2) * (1 - v2)| :=
          div_le_self (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hden1
      _ ≤ (16 * ∑ i ∈ univ.erase j, |q1 i - q2 i|) * 17 :=
          mul_le_mul hc_diff hnum_le (abs_nonneg _) (by positivity)
      _ = 272 * ∑ i ∈ univ.erase j, |q1 i - q2 i| := by ring
  have hsplit : divStep n q1 j u1 v1 - divStep n q2 j u2 v2 =
      (F c1 u1 v1 - F c1 u2 v1) + (F c1 u2 v1 - F c1 u2 v2) + (F c1 u2 v2 - F c2 u2 v2) := by
    unfold divStep; dsimp only [F, c1, c2]; ring
  rw [hsplit]
  have htri : |((F c1 u1 v1 - F c1 u2 v1) + (F c1 u2 v1 - F c1 u2 v2)) + (F c1 u2 v2 - F c2 u2 v2)| ≤
      |F c1 u1 v1 - F c1 u2 v1| + |F c1 u2 v1 - F c1 u2 v2| + |F c1 u2 v2 - F c2 u2 v2| :=
    (abs_add_le ((F c1 u1 v1 - F c1 u2 v1) + (F c1 u2 v1 - F c1 u2 v2)) (F c1 u2 v2 - F c2 u2 v2)).trans
      (add_le_add (abs_add_le (F c1 u1 v1 - F c1 u2 v1) (F c1 u2 v1 - F c1 u2 v2)) le_rfl)
  linarith only [htri, hT1, hT2, hT3, abs_nonneg (u1 - u2), abs_nonneg (v1 - v2)]

lemma exp_24_small_div_d_le_dpow (hd : 2 ≤ n + 1) (ε : ℝ) (h : 0 < ε) :
    Real.exp (24 * D0.small hd ε) / ((n + 1 : ℕ) : ℝ) ≤
      dpow n (1 - epsZ8 hd ε / 2) := by
  have hd2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith only [hd2]
  have h150 := small_150_le_epsZ8_log hd ε h
  have hs0 := (D0.small_pos hd h).le
  unfold dpow
  rw [Real.rpow_def_of_pos hd0, div_eq_mul_inv, ← Real.exp_log hd0, Real.log_exp, ← Real.exp_neg, ← Real.exp_add]
  refine Real.exp_le_exp.mpr ?_
  have hrw : Real.log ((n + 1 : ℕ) : ℝ) * -(1 - epsZ8 hd ε / 2) =
      -Real.log ((n + 1 : ℕ) : ℝ) + epsZ8 hd ε * Real.log ((n + 1 : ℕ) : ℝ) / 2 := by ring
  rw [hrw]
  linarith only [h150, hs0]

lemma dpow_epsZ8_le_thetaR2_pow (hd : 2 ≤ n + 1) (ε : ℝ) (h : 0 < ε) (k : ℕ) :
    dpow n ((1 - epsZ8 hd ε / 2) * (k : ℝ)) ≤ thetaR2 hd ε ^ k := by
  have hd2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith only [hd2]
  have hlog : 0 < Real.log ((n + 1 : ℕ) : ℝ) := ConcreteCA1.L.log_pos_of_two_le hd
  have hbase : dpow n (1 - epsZ8 hd ε / 2) ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * Real.exp (D0.early hd ε) := by
    unfold dpow
    rw [Real.rpow_def_of_pos hd0, ← Real.exp_log hd0, Real.log_exp, ← Real.exp_neg, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have heps : epsZ8 hd ε ≤ decRate hd ε / 2 := epsZ8_le_decRate_half hd ε
    have hdec : decRate hd ε * Real.log ((n + 1 : ℕ) : ℝ) = D0.beta hd ε / 4 := by
      unfold decRate; field_simp [hlog.ne']
    have hbe : D0.beta hd ε ≤ D0.early hd ε := min_le_left _ _
    have hbp : 0 ≤ D0.beta hd ε := (D0.beta_pos hd h).le
    have h1 : epsZ8 hd ε / 2 * Real.log ((n + 1 : ℕ) : ℝ) ≤ D0.beta hd ε / 16 := by
      have : epsZ8 hd ε * Real.log ((n + 1 : ℕ) : ℝ) ≤ (decRate hd ε / 2) * Real.log ((n + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right heps hlog.le
      linarith only [this, hdec]
    have hrw : Real.log ((n + 1 : ℕ) : ℝ) * -(1 - epsZ8 hd ε / 2) =
        -Real.log ((n + 1 : ℕ) : ℝ) + epsZ8 hd ε / 2 * Real.log ((n + 1 : ℕ) : ℝ) := by ring
    rw [hrw]
    linarith only [h1, hbe, hbp]
  have hpow : dpow n ((1 - epsZ8 hd ε / 2) * (k : ℝ)) = dpow n (1 - epsZ8 hd ε / 2) ^ k := by
    unfold dpow
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le]
    congr 1; ring
  rw [hpow]
  exact pow_le_pow_left₀ (dpow_nonneg _ _) (hbase.trans (stopBase_le_thetaR2 hd ε)) k

/-- Constant converting `dpow ((1 - epsZ8/2) * la(g))` to `thetaR2 ^ g`. -/
def C_la {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) : ℝ :=
  (d : ℝ) ^ (4 * D0.buffer d (D0.small hd ε) + D0.len d (D0.small hd ε) + 5)

lemma C_la_pos {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) : 0 < C_la hd ε := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  unfold C_la; positivity

lemma dpow_la_le_thetaR2_pow (hd : 2 ≤ n + 1) (ε : ℝ) (h : 0 < ε) (g : ℕ) :
    let s₀ := D0.small hd ε
    let Lblk := D0.len (n + 1) s₀
    let Bbuf := D0.buffer (n + 1) s₀
    let ω := ConcreteCA1.L.omegaT (n + 1) (D0.early hd ε)
    dpow n ((1 - epsZ8 hd ε / 2) * (la Lblk (lamK ω g Bbuf) : ℝ)) ≤
      C_la hd ε * thetaR2 hd ε ^ g := by
  dsimp only
  let s₀ := D0.small hd ε
  let Lblk := D0.len (n + 1) s₀
  let Bbuf := D0.buffer (n + 1) s₀
  let ω := ConcreteCA1.L.omegaT (n + 1) (D0.early hd ε)
  have hd2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith only [hd2]
  have hlog : 0 < Real.log ((n + 1 : ℕ) : ℝ) := ConcreteCA1.L.log_pos_of_two_le hd
  have hL1 : 1 ≤ Lblk := le_trans (by decide : 1 ≤ 8) (le_max_left 8 _)
  have hL0 : (0 : ℝ) < Lblk := by exact_mod_cast hL1
  -- Lower bound `la Lblk (lamK ω g Bbuf) ≥ (1 - ω) * g - (4 * Bbuf + Lblk + 5)`
  have hla_ge : (1 - ω) * (g : ℝ) - ((4 * Bbuf + Lblk + 5 : ℕ) : ℝ) ≤
      (la Lblk (lamK ω g Bbuf) : ℝ) := by
    by_cases hlam : 1 ≤ lamK ω g Bbuf
    · have hspec := (Probe2Layout.la_spec hL1 hlam).2
      have hrew : (Lblk * (⌊(lamK ω g Bbuf - 1) / (Lblk : ℝ)⌋₊ + 1) : ℝ) =
          (la Lblk (lamK ω g Bbuf) : ℝ) + (Lblk : ℝ) := by
        unfold la; push_cast; ring
      rw [hrew] at hspec
      unfold lamK at hspec ⊢
      push_cast; linarith only [hspec]
    · unfold lamK at hlam
      have hnn : (0 : ℝ) ≤ (la Lblk (lamK ω g Bbuf) : ℝ) := Nat.cast_nonneg _
      push_cast; linarith only [hlam, hnn, hL0]
  -- Rate check: `(1 - epsZ8/2) * (1 - ω) * log d ≥ log d - D0.early`
  have hrate : (Real.log ((n + 1 : ℕ) : ℝ) - D0.early hd ε) ≤
      (1 - epsZ8 hd ε / 2) * (1 - ω) * Real.log ((n + 1 : ℕ) : ℝ) := by
    have heps : epsZ8 hd ε ≤ decRate hd ε / 2 := epsZ8_le_decRate_half hd ε
    have hdec : decRate hd ε * Real.log ((n + 1 : ℕ) : ℝ) = D0.beta hd ε / 4 := by
      unfold decRate; field_simp [hlog.ne']
    have hbe : D0.beta hd ε ≤ D0.early hd ε := min_le_left _ _
    have hbp : 0 ≤ D0.beta hd ε := (D0.beta_pos hd h).le
    have h1 : epsZ8 hd ε / 2 * Real.log ((n + 1 : ℕ) : ℝ) ≤ D0.early hd ε / 16 := by
      have : epsZ8 hd ε * Real.log ((n + 1 : ℕ) : ℝ) ≤ (decRate hd ε / 2) * Real.log ((n + 1 : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right heps hlog.le
      linarith only [this, hdec, hbe]
    have hω_le : ω ≤ D0.early hd ε / (4 * Real.log ((n + 1 : ℕ) : ℝ)) := min_le_right _ _
    have hω_log : ω * Real.log ((n + 1 : ℕ) : ℝ) ≤ D0.early hd ε / 4 := by
      have := mul_le_mul_of_nonneg_right hω_le hlog.le
      have heq : D0.early hd ε / (4 * Real.log ((n + 1 : ℕ) : ℝ)) * Real.log ((n + 1 : ℕ) : ℝ) =
          D0.early hd ε / 4 := by field_simp [hlog.ne']
      linarith only [this, heq]
    have hω0 : 0 ≤ ω := le_min (by norm_num) (div_nonneg (D0.early_pos hd h).le (by positivity))
    have heps0 : 0 ≤ epsZ8 hd ε := (epsZ8_pos hd ε h).le
    have hprod_nn : 0 ≤ (epsZ8 hd ε / 2) * ω * Real.log ((n + 1 : ℕ) : ℝ) := by positivity
    nlinarith only [h1, hω_log, hprod_nn, D0.early_pos hd h]
  have heps_le1 : epsZ8 hd ε / 2 ≤ 1 := by
    have h1 := epsZ8_le_decRate_half hd ε
    have h2 := beta_le_tiny_log hd ε h
    have hdec : decRate hd ε = D0.beta hd ε / (4 * Real.log ((n + 1 : ℕ) : ℝ)) := rfl
    have : decRate hd ε ≤ 1 := by rw [hdec, div_le_one (by positivity)]; linarith only [h2, hlog]
    linarith only [h1, this]
  have hmain : dpow n ((1 - epsZ8 hd ε / 2) * (la Lblk (lamK ω g Bbuf) : ℝ)) ≤
      C_la hd ε * (((n + 1 : ℕ) : ℝ)⁻¹ * Real.exp (D0.early hd ε)) ^ g := by
    unfold dpow C_la
    rw [Real.rpow_def_of_pos hd0, mul_pow, inv_pow, ← Real.exp_nat_mul,
      ← Real.rpow_natCast ((n + 1 : ℕ) : ℝ), ← Real.rpow_natCast ((n + 1 : ℕ) : ℝ),
      Real.rpow_def_of_pos hd0, Real.rpow_def_of_pos hd0,
      ← Real.exp_neg, ← Real.exp_add, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hmul := mul_le_mul_of_nonneg_left hla_ge (show 0 ≤ 1 - epsZ8 hd ε / 2 by linarith only [heps_le1])
    have hstep1 : Real.log ((n + 1 : ℕ) : ℝ) * -((1 - epsZ8 hd ε / 2) * (la Lblk (lamK ω g Bbuf) : ℝ)) ≤
        Real.log ((n + 1 : ℕ) : ℝ) * ((1 - epsZ8 hd ε / 2) * ((4 * Bbuf + Lblk + 5 : ℕ) : ℝ)) -
          ((1 - epsZ8 hd ε / 2) * (1 - ω) * Real.log ((n + 1 : ℕ) : ℝ)) * (g : ℝ) := by
      nlinarith only [hmul, hlog]
    have hstep2 : Real.log ((n + 1 : ℕ) : ℝ) * ((1 - epsZ8 hd ε / 2) * ((4 * Bbuf + Lblk + 5 : ℕ) : ℝ)) ≤
        Real.log ((n + 1 : ℕ) : ℝ) * ((4 * Bbuf + Lblk + 5 : ℕ) : ℝ) := by
      have heps0 : 0 ≤ epsZ8 hd ε := (epsZ8_pos hd ε h).le
      have hc0 : (0 : ℝ) ≤ ((4 * Bbuf + Lblk + 5 : ℕ) : ℝ) := Nat.cast_nonneg _
      have h0 : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) * ((epsZ8 hd ε / 2) * ((4 * Bbuf + Lblk + 5 : ℕ) : ℝ)) := by positivity
      have hrw : Real.log ((n + 1 : ℕ) : ℝ) * ((1 - epsZ8 hd ε / 2) * ((4 * Bbuf + Lblk + 5 : ℕ) : ℝ)) =
          Real.log ((n + 1 : ℕ) : ℝ) * ((4 * Bbuf + Lblk + 5 : ℕ) : ℝ) -
            Real.log ((n + 1 : ℕ) : ℝ) * ((epsZ8 hd ε / 2) * ((4 * Bbuf + Lblk + 5 : ℕ) : ℝ)) := by ring
      linarith only [h0, hrw]
    have hstep3 : -((1 - epsZ8 hd ε / 2) * (1 - ω) * Real.log ((n + 1 : ℕ) : ℝ)) * (g : ℝ) ≤
        -(Real.log ((n + 1 : ℕ) : ℝ) - D0.early hd ε) * (g : ℝ) := by
      nlinarith only [hrate, Nat.cast_nonneg (α := ℝ) g]
    have hgoal_rw : Real.log ((n + 1 : ℕ) : ℝ) * ((4 * Bbuf + Lblk + 5 : ℕ) : ℝ) +
        (-(Real.log ((n + 1 : ℕ) : ℝ) * (g : ℝ)) + (g : ℝ) * D0.early hd ε) =
        Real.log ((n + 1 : ℕ) : ℝ) * ((4 * Bbuf + Lblk + 5 : ℕ) : ℝ) +
        -(Real.log ((n + 1 : ℕ) : ℝ) - D0.early hd ε) * (g : ℝ) := by ring
    change Real.log ((n + 1 : ℕ) : ℝ) * -((1 - epsZ8 hd ε / 2) * (la Lblk (lamK ω g Bbuf) : ℝ)) ≤
      Real.log ((n + 1 : ℕ) : ℝ) * ((4 * Bbuf + Lblk + 5 : ℕ) : ℝ) +
        (-(Real.log ((n + 1 : ℕ) : ℝ) * (g : ℝ)) + (g : ℝ) * D0.early hd ε)
    rw [hgoal_rw]
    linarith only [hstep1, hstep2, hstep3]
  exact hmain.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) (stopBase_le_thetaR2 hd ε) g) (C_la_pos hd ε).le)

end DivDiffBall

/-! ## 2. Perturbation of `tvO`, `k4_divdiff`, `bA`, and `k3Q` on deep trees -/

section TreePerturb

variable {n : ℕ}

lemma chainPath_take_eq {J : ℕ → Fin (n + 1)} {k l : ℕ} (hkl : k ≤ l) :
    (SC.Phi.K4.chainPath J l).take k = SC.Phi.K4.chainPath J k := by
  apply List.ext_getElem
  · simp [SC.Phi.K4.chainPath, min_eq_left hkl]
  · intro i h1 h2; simp [SC.Phi.K4.chainPath]

lemma chainPath_succ_eq {J : ℕ → Fin (n + 1)} (k : ℕ) :
    SC.Phi.K4.chainPath J (k + 1) = SC.Phi.K4.chainPath J k ++ [J k] := by
  simp [SC.Phi.K4.chainPath, List.range_succ]

lemma tvO_eq_tv_of_not_prefix (T : PTree n) (σ : Pos n → Bool) (a : Pos n) (pa : ℝ) :
    ∀ (p : Pos n), ¬ p <+: a → ¬ a <+: p → tvO T σ a pa p = tv T σ p := by
  intro p hnp hnp2
  unfold tvO tv Bridge.occ
  have hsub_cut : (cutAt T a).sub p = T.sub p := by
    have haux : ∀ (t : PTree n) (q r : Pos n), ¬ r <+: q → ¬ q <+: r → (cutAt t q).sub r = t.sub r := by
      intro t
      induction t with
      | leaf =>
        intro q r _ _
        cases q <;> cases r <;> simp [cutAt, PTree.sub]
      | node c ih =>
        intro q r hnr hnq
        cases q with
        | nil => exact absurd List.nil_prefix hnq
        | cons i q' =>
          cases r with
          | nil => exact absurd List.nil_prefix hnr
          | cons j r' =>
            simp only [cutAt, PTree.sub]
            by_cases hij : j = i
            · subst hij
              rw [if_pos rfl]
              exact ih j q' r' (fun hpre => hnr (List.cons_prefix_cons.mpr ⟨rfl, hpre⟩))
                (fun hpre => hnq (List.cons_prefix_cons.mpr ⟨rfl, hpre⟩))
            · rw [if_neg hij]
    exact haux T a p hnp hnp2
  rw [hsub_cut]
  cases hsp : T.sub p with
  | none => rfl
  | some s =>
    refine val_congr_leaves s fun γ _ => ?_
    have hne : p ++ γ ≠ a := fun he => hnp (he ▸ List.prefix_append p γ)
    dsimp only; rw [if_neg hne]

private lemma tvO_node_eq (T : PTree n) (σ : Pos n → Bool) (a : Pos n) (pa : ℝ) (p : Pos n)
    (hp : p ∈ nodes (cutAt T a)) :
    tvO T σ a pa p = psiK (𝕜 := ℝ) (fun i => tvO T σ a pa (p ++ [i])) := by
  have hsub : ∀ (t : PTree n) (q : Pos n), q ∈ nodes t → ∃ c, t.sub q = some (.node c) := by
    intro t; induction t with
    | leaf => intro q hq; simp [nodes] at hq
    | node c ih =>
      intro q hq
      cases q with
      | nil => exact ⟨c, rfl⟩
      | cons i q' =>
        simp only [nodes, mem_insert, reduceCtorEq, false_or, mem_biUnion, mem_univ, true_and,
          mem_image, List.cons.injEq] at hq
        obtain ⟨j, w, hw, rfl, rfl⟩ := hq
        exact ih j w hw
  obtain ⟨c, hc⟩ := hsub (cutAt T a) p hp
  have h := Bridge.occ_node (t := cutAt T a) (σ := fun δ => if δ = a then pa else sp σ δ) hc
  simpa only [tvO, psiK, SCAng.fwdV, RCLike.ofReal_real_eq_id, id_eq] using h

lemma tvO_chain_rec (T : PTree n) (σ : Pos n → Bool) (J : ℕ → Fin (n + 1)) {k l : ℕ}
    (hkl : k < l) (pa : ℝ) (hnd : SC.Phi.K4.chainPath J k ∈ nodes T) :
    tvO T σ (SC.Phi.K4.chainPath J l) pa (SC.Phi.K4.chainPath J k) =
      psiK (𝕜 := ℝ) (fun i =>
        if i = J k then tvO T σ (SC.Phi.K4.chainPath J l) pa (SC.Phi.K4.chainPath J (k + 1))
        else tv T σ (SC.Phi.K4.chainPath J k ++ [i])) := by
  let a := SC.Phi.K4.chainPath J l
  let ck := SC.Phi.K4.chainPath J k
  have hck_lt : ck.length < a.length := by simp [ck, a, SC.Phi.K4.chainPath]; exact hkl
  have hck_ne : ck ≠ a := fun h => by have := congrArg List.length h; omega
  have hck_nd : ck ∈ nodes (cutAt T a) := by
    have haux : ∀ (t : PTree n) (q r : Pos n), r ∈ nodes t → r ≠ q → r <+: q → r ∈ nodes (cutAt t q) := by
      intro t
      induction t with
      | leaf => intro _ _ hr _ _; simp [nodes] at hr
      | node c ih =>
        intro q r hr hne hpre
        cases q with
        | nil => exact absurd (List.prefix_nil.mp hpre) hne
        | cons i q' =>
          cases r with
          | nil => simp [cutAt, nodes]
          | cons j r' =>
            obtain ⟨rfl, hpre'⟩ := List.cons_prefix_cons.mp hpre
            simp only [nodes, mem_insert, reduceCtorEq, false_or, mem_biUnion, mem_univ, true_and,
              mem_image, List.cons.injEq] at hr
            obtain ⟨j', w, hw, rfl, rfl⟩ := hr
            simp only [cutAt, nodes, mem_insert, reduceCtorEq, false_or, mem_biUnion, mem_univ,
              true_and, mem_image, List.cons.injEq]
            refine ⟨j', w, ?_, rfl, rfl⟩
            rw [if_pos rfl]
            exact ih j' q' w hw (fun h => hne (by rw [h])) hpre'
    exact haux T a ck hnd hck_ne (by dsimp only [ck, a]; rw [← chainPath_take_eq hkl.le]; exact List.take_prefix _ _)
  have hrec := tvO_node_eq T σ a pa ck hck_nd
  rw [hrec]
  congr 1; funext i
  by_cases hi : i = J k
  · subst hi; rw [if_pos rfl, ← chainPath_succ_eq]
  · rw [if_neg hi]
    have hnp1 : ¬ (ck ++ [i]) <+: a := fun hpre => by
      have htk := List.prefix_iff_eq_take.mp hpre
      have hlen : (ck ++ [i]).length = k + 1 := by simp [ck, SC.Phi.K4.chainPath]
      rw [hlen, chainPath_take_eq hkl, chainPath_succ_eq] at htk
      exact hi (List.cons.inj (List.append_cancel_left htk)).1
    have hnp2 : ¬ a <+: (ck ++ [i]) := fun hpre => by
      have hlen : a.length ≤ (ck ++ [i]).length := hpre.length_le
      have hlen1 : (ck ++ [i]).length = k + 1 := by simp [ck, SC.Phi.K4.chainPath]
      have hlen2 : a.length = l := by simp [a, SC.Phi.K4.chainPath]
      have heq : a = ck ++ [i] := by
        have h1 := List.prefix_iff_eq_take.mp hpre
        rw [List.take_of_length_le (by omega)] at h1; exact h1
      exact hnp1 (heq ▸ List.prefix_refl _)
    exact tvO_eq_tv_of_not_prefix T σ a pa (ck ++ [i]) hnp1 hnp2

lemma tvO_at_a (T : PTree n) (σ : Pos n → Bool) (a : Pos n) (pa : ℝ)
    (hmem : a ∈ nodes T ∨ a ∈ leaves T) :
    tvO T σ a pa a = pa := by
  have hsub : (cutAt T a).sub a = some .leaf := by
    have haux : ∀ (t : PTree n) (q : Pos n), (q ∈ nodes t ∨ q ∈ leaves t) → (cutAt t q).sub q = some .leaf := by
      intro t
      induction t with
      | leaf =>
        intro q hq
        rcases hq with h | h
        · simp [nodes] at h
        · simp only [leaves, mem_singleton] at h; subst h; rfl
      | node c ih =>
        intro q hq
        cases q with
        | nil => rfl
        | cons j q' =>
          simp only [cutAt, PTree.sub, ↓reduceIte]
          apply ih j q'
          rcases hq with h | h
          · simp only [nodes, mem_insert, reduceCtorEq, false_or, mem_biUnion, mem_univ, true_and,
              mem_image, List.cons.injEq] at h
            obtain ⟨_, _, hw, rfl, rfl⟩ := h; exact Or.inl hw
          · simp only [leaves, mem_biUnion, mem_univ, true_and, mem_image, List.cons.injEq] at h
            obtain ⟨_, _, hw, rfl, rfl⟩ := h; exact Or.inr hw
    exact haux T a hmem
  unfold tvO Bridge.occ
  rw [hsub]
  simp [Bridge.val]

/-- Perturbation of `tvO` along the chain `a = chainPath J l`. -/
lemma tvO_diff_chain_le (hd : 2 ≤ n + 1) (ε : ℝ) (h : 0 < ε)
    (T₁ T₂ : PTree n) (σ₁ σ₂ : Pos n → Bool) (J : ℕ → Fin (n + 1)) (l : ℕ)
    (hmn₁ : l + ConcreteCA1.L.bblkT (n + 1) (D0.small hd ε) + 1 ≤ T₁.mn)
    (hmn₂ : l + ConcreteCA1.L.bblkT (n + 1) (D0.small hd ε) + 1 ≤ T₂.mn) :
    let a := SC.Phi.K4.chainPath J l
    let M := Real.exp (24 * D0.small hd ε) / ((n + 1 : ℕ) : ℝ)
    ∀ k ≤ l,
      |tvO T₁ σ₁ a (pN n) (SC.Phi.K4.chainPath J k) -
        tvO T₂ σ₂ a (pN n) (SC.Phi.K4.chainPath J k)| ≤
      ∑ j ∈ Finset.Ico k l, M ^ (j + 1 - k) *
        ∑ i ∈ univ.erase (J j),
          |tv T₁ σ₁ (SC.Phi.K4.chainPath J j ++ [i]) - tv T₂ σ₂ (SC.Phi.K4.chainPath J j ++ [i])| := by
  dsimp only
  let a := SC.Phi.K4.chainPath J l
  let b := ConcreteCA1.L.bblkT (n + 1) (D0.small hd ε)
  let r0 := 4 * D0.small hd ε
  let M := Real.exp (24 * D0.small hd ε) / ((n + 1 : ℕ) : ℝ)
  have hb1 : 1 ≤ b := le_trans (by decide : 1 ≤ 2) (ConcreteCA1.L.blocks_pos (n + 1) (D0.small hd ε)).2
  have hr0 : 0 ≤ r0 := mul_nonneg (by norm_num) (D0.small_pos hd h).le
  have hr100 : r0 ≤ 1 / 100 := four_small_le_100 hd ε h
  have hM0 : 0 ≤ M := by positivity
  have hball : ∀ (T : PTree n) (σ : Pos n → Bool),
      l + b + 1 ≤ T.mn → ∀ (ov : Option (Pos n × ℝ)), (∀ a' pa', ov = some (a', pa') → pa' = pN n) →
      ∀ (p : Pos n), p.length ≤ l → NotBelowOv ov p → InBall n r0 (tf T σ ov p : ℂ) := by
    intro T σ hmn ov hpa p hp hnb
    obtain ⟨s, hs, hsmn⟩ := sub_some_of_lt_mn T p (by omega)
    exact sandI_inBall hd ε h (tf_mem_sandB hd hb1 T σ ov hpa p hnb s hs (by omega))
  -- Induction on `m = l - k`
  have hind : ∀ (m k : ℕ), k + m = l →
      |tvO T₁ σ₁ a (pN n) (SC.Phi.K4.chainPath J k) -
        tvO T₂ σ₂ a (pN n) (SC.Phi.K4.chainPath J k)| ≤
      ∑ j ∈ Finset.Ico k l, M ^ (j + 1 - k) *
        ∑ i ∈ univ.erase (J j),
          |tv T₁ σ₁ (SC.Phi.K4.chainPath J j ++ [i]) - tv T₂ σ₂ (SC.Phi.K4.chainPath J j ++ [i])| := by
    intro m
    induction m with
    | zero =>
      intro k hk
      have hkl : k = l := by omega
      subst hkl
      have ha₁ : a ∈ nodes T₁ := mem_nodes_of_lt_mn T₁ a (by simp [a, SC.Phi.K4.chainPath]; omega)
      have ha₂ : a ∈ nodes T₂ := mem_nodes_of_lt_mn T₂ a (by simp [a, SC.Phi.K4.chainPath]; omega)
      rw [tvO_at_a T₁ σ₁ a (pN n) (Or.inl ha₁), tvO_at_a T₂ σ₂ a (pN n) (Or.inl ha₂),
        sub_self, abs_zero, Finset.Ico_self, sum_empty]
    | succ m ih =>
      intro k hk
      have hkl : k < l := by omega
      have hnd₁ : SC.Phi.K4.chainPath J k ∈ nodes T₁ :=
        mem_nodes_of_lt_mn T₁ _ (by simp [SC.Phi.K4.chainPath]; omega)
      have hnd₂ : SC.Phi.K4.chainPath J k ∈ nodes T₂ :=
        mem_nodes_of_lt_mn T₂ _ (by simp [SC.Phi.K4.chainPath]; omega)
      rw [tvO_chain_rec T₁ σ₁ J hkl (pN n) hnd₁, tvO_chain_rec T₂ σ₂ J hkl (pN n) hnd₂]
      let u1 : Fin (n + 1) → ℝ := fun i =>
        if i = J k then tvO T₁ σ₁ a (pN n) (SC.Phi.K4.chainPath J (k + 1))
        else tv T₁ σ₁ (SC.Phi.K4.chainPath J k ++ [i])
      let u2 : Fin (n + 1) → ℝ := fun i =>
        if i = J k then tvO T₂ σ₂ a (pN n) (SC.Phi.K4.chainPath J (k + 1))
        else tv T₂ σ₂ (SC.Phi.K4.chainPath J k ++ [i])
      have hu1_b : ∀ i, InBall n r0 (u1 i : ℂ) := fun i => by
        dsimp only [u1]; split_ifs with hi
        · exact hball T₁ σ₁ hmn₁ (some (a, pN n)) (fun _ _ he => (Prod.mk.inj (Option.some.inj he)).2.symm)
            (SC.Phi.K4.chainPath J (k + 1)) (by simp [SC.Phi.K4.chainPath]; omega)
            (fun a' _ he ⟨hpre, hne⟩ => by
              obtain rfl := (Prod.mk.inj (Option.some.inj he)).1
              have hlen := hpre.length_le; simp [a, SC.Phi.K4.chainPath] at hlen
              have h1 := List.prefix_iff_eq_take.mp hpre
              rw [List.take_of_length_le (by simp [a, SC.Phi.K4.chainPath]; omega)] at h1
              exact hne h1)
        · exact hball T₁ σ₁ hmn₁ none (fun _ _ he => by cases he)
            (SC.Phi.K4.chainPath J k ++ [i]) (by simp [SC.Phi.K4.chainPath]; omega)
            (fun _ _ he => by cases he)
      have hu2_b : ∀ i, InBall n r0 (u2 i : ℂ) := fun i => by
        dsimp only [u2]; split_ifs with hi
        · exact hball T₂ σ₂ hmn₂ (some (a, pN n)) (fun _ _ he => (Prod.mk.inj (Option.some.inj he)).2.symm)
            (SC.Phi.K4.chainPath J (k + 1)) (by simp [SC.Phi.K4.chainPath]; omega)
            (fun a' _ he ⟨hpre, hne⟩ => by
              obtain rfl := (Prod.mk.inj (Option.some.inj he)).1
              have hlen := hpre.length_le; simp [a, SC.Phi.K4.chainPath] at hlen
              have h1 := List.prefix_iff_eq_take.mp hpre
              rw [List.take_of_length_le (by simp [a, SC.Phi.K4.chainPath]; omega)] at h1
              exact hne h1)
        · exact hball T₂ σ₂ hmn₂ none (fun _ _ he => by cases he)
            (SC.Phi.K4.chainPath J k ++ [i]) (by simp [SC.Phi.K4.chainPath]; omega)
            (fun _ _ he => by cases he)
      have hlip := psiK_lip_ball hd hr0 hr100 (fun i => (u1 i : ℂ)) (fun i => (u2 i : ℂ)) hu1_b hu2_b
      have hpsi_real : ∀ u : Fin (n + 1) → ℝ,
          psiK (n := n) (𝕜 := ℂ) (fun i => (u i : ℂ)) = ((psiK (n := n) (𝕜 := ℝ) u : ℝ) : ℂ) := by
        intro u; unfold psiK; push_cast; rfl
      rw [hpsi_real u1, hpsi_real u2, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hlip
      have hsum_eq : ∑ i : Fin (n + 1), ‖(u1 i : ℂ) - (u2 i : ℂ)‖ =
          |tvO T₁ σ₁ a (pN n) (SC.Phi.K4.chainPath J (k + 1)) -
            tvO T₂ σ₂ a (pN n) (SC.Phi.K4.chainPath J (k + 1))| +
          ∑ i ∈ univ.erase (J k),
            |tv T₁ σ₁ (SC.Phi.K4.chainPath J k ++ [i]) - tv T₂ σ₂ (SC.Phi.K4.chainPath J k ++ [i])| := by
        rw [← Finset.add_sum_erase univ _ (mem_univ (J k))]
        congr 1
        · simp [u1, u2, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        · refine sum_congr rfl fun i hi => ?_
          have hne := ne_of_mem_erase hi
          simp [u1, u2, hne, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      rw [hsum_eq, show 6 * r0 = 24 * D0.small hd ε by dsimp only [r0]; ring] at hlip
      have hih := ih (k + 1) (by omega)
      have hIco : Finset.Ico k l = insert k (Finset.Ico (k + 1) l) := by
        ext j; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, sum_insert (by simp), show k + 1 - k = 1 by omega, pow_one]
      have hpull : M * ∑ j ∈ Finset.Ico (k + 1) l, M ^ (j + 1 - (k + 1)) *
            ∑ i ∈ univ.erase (J j),
              |tv T₁ σ₁ (SC.Phi.K4.chainPath J j ++ [i]) - tv T₂ σ₂ (SC.Phi.K4.chainPath J j ++ [i])| =
          ∑ j ∈ Finset.Ico (k + 1) l, M ^ (j + 1 - k) *
            ∑ i ∈ univ.erase (J j),
              |tv T₁ σ₁ (SC.Phi.K4.chainPath J j ++ [i]) - tv T₂ σ₂ (SC.Phi.K4.chainPath J j ++ [i])| := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun j hj => ?_
        have hj1 := (Finset.mem_Ico.mp hj).1
        rw [← mul_assoc, ← pow_succ', show j + 1 - (k + 1) + 1 = j + 1 - k by omega]
      calc |psiK (𝕜 := ℝ) u1 - psiK (𝕜 := ℝ) u2|
          ≤ M * (|tvO T₁ σ₁ a (pN n) (SC.Phi.K4.chainPath J (k + 1)) -
                tvO T₂ σ₂ a (pN n) (SC.Phi.K4.chainPath J (k + 1))| +
              ∑ i ∈ univ.erase (J k),
                |tv T₁ σ₁ (SC.Phi.K4.chainPath J k ++ [i]) - tv T₂ σ₂ (SC.Phi.K4.chainPath J k ++ [i])|) := hlip
        _ ≤ M * ((∑ j ∈ Finset.Ico (k + 1) l, M ^ (j + 1 - (k + 1)) *
                ∑ i ∈ univ.erase (J j),
                  |tv T₁ σ₁ (SC.Phi.K4.chainPath J j ++ [i]) - tv T₂ σ₂ (SC.Phi.K4.chainPath J j ++ [i])|) +
              ∑ i ∈ univ.erase (J k),
                |tv T₁ σ₁ (SC.Phi.K4.chainPath J k ++ [i]) - tv T₂ σ₂ (SC.Phi.K4.chainPath J k ++ [i])|) :=
            mul_le_mul_of_nonneg_left (add_le_add hih le_rfl) hM0
        _ = M * ∑ i ∈ univ.erase (J k),
              |tv T₁ σ₁ (SC.Phi.K4.chainPath J k ++ [i]) - tv T₂ σ₂ (SC.Phi.K4.chainPath J k ++ [i])| +
            M * ∑ j ∈ Finset.Ico (k + 1) l, M ^ (j + 1 - (k + 1)) *
              ∑ i ∈ univ.erase (J j),
                |tv T₁ σ₁ (SC.Phi.K4.chainPath J j ++ [i]) - tv T₂ σ₂ (SC.Phi.K4.chainPath J j ++ [i])| := by ring
        _ = _ := by rw [hpull]
  intro k hkl
  exact hind (l - k) k (by omega)

lemma sum_tvO_diff_chain_le (hd : 2 ≤ n + 1) (ε : ℝ) (h : 0 < ε)
    (T₁ T₂ : PTree n) (σ₁ σ₂ : Pos n → Bool) (J : ℕ → Fin (n + 1)) (l : ℕ)
    (hmn₁ : l + ConcreteCA1.L.bblkT (n + 1) (D0.small hd ε) + 1 ≤ T₁.mn)
    (hmn₂ : l + ConcreteCA1.L.bblkT (n + 1) (D0.small hd ε) + 1 ≤ T₂.mn) :
    let a := SC.Phi.K4.chainPath J l
    ∑ k ∈ range (l + 1),
        |tvO T₁ σ₁ a (pN n) (SC.Phi.K4.chainPath J k) -
          tvO T₂ σ₂ a (pN n) (SC.Phi.K4.chainPath J k)| ≤
      2 * ∑ j ∈ range l, ∑ i ∈ univ.erase (J j),
        |tv T₁ σ₁ (SC.Phi.K4.chainPath J j ++ [i]) - tv T₂ σ₂ (SC.Phi.K4.chainPath J j ++ [i])| := by
  dsimp only
  let a := SC.Phi.K4.chainPath J l
  let M := Real.exp (24 * D0.small hd ε) / ((n + 1 : ℕ) : ℝ)
  have hd2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  have hM0 : 0 ≤ M := by positivity
  have hM_le : M ≤ 2 / 3 := by
    have h4 := four_small_le_100 hd ε h
    have hexp : Real.exp (24 * D0.small hd ε) ≤ 4 / 3 := by
      have h24nn : 0 ≤ 24 * D0.small hd ε := mul_nonneg (by norm_num) (D0.small_pos hd h).le
      have h1 : 24 * D0.small hd ε ≤ 1 / 10 := by linarith only [h4]
      have h2 := Real.exp_bound (x := 24 * D0.small hd ε) (n := 1)
        (by rw [abs_of_nonneg h24nn]; linarith only [h1]) (by decide)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
        pow_zero, pow_one, zero_add, Nat.cast_one, div_one, abs_of_nonneg h24nn,
        Nat.succ_eq_add_one] at h2
      norm_num at h2
      linarith only [(abs_le.mp h2).2, h1]
    calc Real.exp (24 * D0.small hd ε) / ((n + 1 : ℕ) : ℝ)
        ≤ (4 / 3) / 2 := div_le_div₀ (by norm_num) hexp (by norm_num) hd2
      _ = 2 / 3 := by norm_num
  let S : ℕ → ℝ := fun j => ∑ i ∈ univ.erase (J j),
    |tv T₁ σ₁ (SC.Phi.K4.chainPath J j ++ [i]) - tv T₂ σ₂ (SC.Phi.K4.chainPath J j ++ [i])|
  have hS0 : ∀ j, 0 ≤ S j := fun _ => sum_nonneg fun _ _ => abs_nonneg _
  have h1 := sum_le_sum fun k hk =>
    tvO_diff_chain_le hd ε h T₁ T₂ σ₁ σ₂ J l hmn₁ hmn₂ k (Nat.lt_succ_iff.mp (mem_range.mp hk))
  refine h1.trans ?_
  have hrew : ∑ k ∈ range (l + 1), ∑ j ∈ Finset.Ico k l, M ^ (j + 1 - k) * S j =
      ∑ j ∈ range l, (∑ k ∈ range (j + 1), M ^ (j + 1 - k)) * S j := by
    have h1' : ∀ k ∈ range (l + 1), ∑ j ∈ Finset.Ico k l, M ^ (j + 1 - k) * S j =
        ∑ j ∈ range l, if k ≤ j then M ^ (j + 1 - k) * S j else 0 := fun k _ => by
      rw [← Finset.sum_filter]
      refine sum_congr ?_ fun _ _ => rfl
      ext j; simp only [Finset.mem_Ico, mem_filter, mem_range]; omega
    rw [sum_congr rfl h1', Finset.sum_comm]
    refine sum_congr rfl fun j hj => ?_
    have hjl := mem_range.mp hj
    rw [Finset.sum_mul, ← Finset.sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext k; simp only [mem_filter, mem_range]; omega
  rw [hrew, Finset.mul_sum]
  refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (hS0 j)
  have hgeom : ∑ k ∈ range (j + 1), M ^ (j + 1 - k) ≤ 2 := by
    have hbij : ∑ k ∈ range (j + 1), M ^ (j + 1 - k) = M * ∑ t ∈ range (j + 1), M ^ t := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun k _ => j - k) (fun k hk => mem_range.mpr (by have := mem_range.mp hk; omega))
        (fun k₁ h₁ k₂ h₂ he => by have := mem_range.mp h₁; have := mem_range.mp h₂; omega)
        (fun t ht => ⟨j - t, mem_range.mpr (by have := mem_range.mp ht; omega), by have := mem_range.mp ht; omega⟩)
        (fun k hk => by have := mem_range.mp hk; rw [show j + 1 - k = (j - k) + 1 by omega, pow_succ'])
    rw [hbij]
    have hsum_le : ∑ t ∈ range (j + 1), M ^ t ≤ 3 := by
      have h1 : ∑ t ∈ range (j + 1), M ^ t = (M ^ (j + 1) - 1) / (M - 1) :=
        geom_sum_eq (by linarith only [hM_le]) (j + 1)
      have h2 : (M ^ (j + 1) - 1) / (M - 1) = (1 - M ^ (j + 1)) / (1 - M) := by
        field_simp [show M - 1 ≠ 0 by linarith only [hM_le], show 1 - M ≠ 0 by linarith only [hM_le]]; ring
      rw [h1, h2, div_le_iff₀ (by linarith only [hM_le])]
      have hpow0 : 0 ≤ M ^ (j + 1) := pow_nonneg hM0 _
      nlinarith only [hM_le, hpow0]
    nlinarith only [hM0, hM_le, hsum_le]
  exact hgeom

/-- **`(K4)` divided-difference perturbation bound**: full `d^{-(1 - epsZ8/2) * l}` decay! -/
theorem divdiff_diff_le (hd : 2 ≤ n + 1) (ε : ℝ) (h : 0 < ε)
    (T₁ T₂ : PTree n) (σ₁ σ₂ : Pos n → Bool) (J : ℕ → Fin (n + 1)) (l : ℕ)
    (hmn₁ : l + ConcreteCA1.L.bblkT (n + 1) (D0.small hd ε) + 1 ≤ T₁.mn)
    (hmn₂ : l + ConcreteCA1.L.bblkT (n + 1) (D0.small hd ε) + 1 ≤ T₂.mn) :
    let a := SC.Phi.K4.chainPath J l
    |(tv T₁ σ₁ [] - tvO T₁ σ₁ a (pN n) []) - (tv T₂ σ₂ [] - tvO T₂ σ₂ a (pN n) [])| ≤
      (1 + 272 * 3 * ((n + 1 : ℕ) : ℝ)) * dpow n ((1 - epsZ8 hd ε / 2) * (l : ℝ)) *
        (|tv T₁ σ₁ a - tv T₂ σ₂ a| +
          ∑ k ∈ range l,
            (|tv T₁ σ₁ (SC.Phi.K4.chainPath J (k + 1)) - tv T₂ σ₂ (SC.Phi.K4.chainPath J (k + 1))| +
              ∑ i ∈ univ.erase (J k),
                |tv T₁ σ₁ (SC.Phi.K4.chainPath J k ++ [i]) - tv T₂ σ₂ (SC.Phi.K4.chainPath J k ++ [i])|)) := by
  dsimp only
  let a := SC.Phi.K4.chainPath J l
  let b := ConcreteCA1.L.bblkT (n + 1) (D0.small hd ε)
  let r0 := 4 * D0.small hd ε
  let M := Real.exp (24 * D0.small hd ε) / ((n + 1 : ℕ) : ℝ)
  have hd2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith only [hd2]
  have hb1 : 1 ≤ b := le_trans (by decide : 1 ≤ 2) (ConcreteCA1.L.blocks_pos (n + 1) (D0.small hd ε)).2
  have hr0 : 0 ≤ r0 := mul_nonneg (by norm_num) (D0.small_pos hd h).le
  have hr100 : r0 ≤ 1 / 100 := four_small_le_100 hd ε h
  have hpN1 : pN n ≤ 1 := by unfold pN; rw [div_le_one hd0]; linarith only [hd2]
  have hnd₁ : ∀ k < l, SC.Phi.K4.chainPath J k ∈ nodes T₁ := fun k hk =>
    mem_nodes_of_lt_mn T₁ _ (by simp [SC.Phi.K4.chainPath]; omega)
  have hnd₂ : ∀ k < l, SC.Phi.K4.chainPath J k ∈ nodes T₂ := fun k hk =>
    mem_nodes_of_lt_mn T₂ _ (by simp [SC.Phi.K4.chainPath]; omega)
  rw [SC.Proj.k4_divdiff T₁ σ₁ J l (pN n) hpN1 hnd₁,
    SC.Proj.k4_divdiff T₂ σ₂ J l (pN n) hpN1 hnd₂]
  let δ₁ : ℕ → ℝ := fun k => divStep n (fun i => tv T₁ σ₁ (SC.Phi.K4.chainPath J k ++ [i])) (J k)
    (tv T₁ σ₁ (SC.Phi.K4.chainPath J (k + 1))) (tvO T₁ σ₁ a (pN n) (SC.Phi.K4.chainPath J (k + 1)))
  let δ₂ : ℕ → ℝ := fun k => divStep n (fun i => tv T₂ σ₂ (SC.Phi.K4.chainPath J k ++ [i])) (J k)
    (tv T₂ σ₂ (SC.Phi.K4.chainPath J (k + 1))) (tvO T₂ σ₂ a (pN n) (SC.Phi.K4.chainPath J (k + 1)))
  change |(tv T₁ σ₁ a - pN n) * ∏ k ∈ range l, δ₁ k - (tv T₂ σ₂ a - pN n) * ∏ k ∈ range l, δ₂ k| ≤ _
  have hball : ∀ (T : PTree n) (σ : Pos n → Bool),
      l + b + 1 ≤ T.mn → ∀ (ov : Option (Pos n × ℝ)), (∀ a' pa', ov = some (a', pa') → pa' = pN n) →
      ∀ (p : Pos n), p.length ≤ l → NotBelowOv ov p → InBall n r0 (tf T σ ov p : ℂ) := by
    intro T σ hmn ov hpa p hp hnb
    obtain ⟨s, hs, hsmn⟩ := sub_some_of_lt_mn T p (by omega)
    exact sandI_inBall hd ε h (tf_mem_sandB hd hb1 T σ ov hpa p hnb s hs (by omega))
  have hδ_le : ∀ k ∈ range l, |δ₁ k| ≤ M ∧ |δ₂ k| ≤ M := fun k hk => by
    have hkl := mem_range.mp hk
    have hb_k : ∀ (T : PTree n) (σ : Pos n → Bool), l + b + 1 ≤ T.mn →
        |divStep n (fun i => tv T σ (SC.Phi.K4.chainPath J k ++ [i])) (J k)
          (tv T σ (SC.Phi.K4.chainPath J (k + 1))) (tvO T σ a (pN n) (SC.Phi.K4.chainPath J (k + 1)))| ≤ M := by
      intro T σ hmn
      have h1 := divStep_abs_le hd hr0 hr100 (fun i => tv T σ (SC.Phi.K4.chainPath J k ++ [i])) (J k)
        (tv T σ (SC.Phi.K4.chainPath J (k + 1))) (tvO T σ a (pN n) (SC.Phi.K4.chainPath J (k + 1)))
        (fun i _ => hball T σ hmn none (fun _ _ he => by cases he) _ (by simp [SC.Phi.K4.chainPath]; omega)
          (fun _ _ he => by cases he))
        (hball T σ hmn none (fun _ _ he => by cases he) _ (by simp [SC.Phi.K4.chainPath]; omega)
          (fun _ _ he => by cases he))
        (hball T σ hmn (some (a, pN n)) (fun _ _ he => (Prod.mk.inj (Option.some.inj he)).2.symm)
          _ (by simp [SC.Phi.K4.chainPath]; omega)
          (fun a' _ he ⟨hpre, hne⟩ => by
            obtain rfl := (Prod.mk.inj (Option.some.inj he)).1
            have hlen := hpre.length_le; simp [a, SC.Phi.K4.chainPath] at hlen
            have h1 := List.prefix_iff_eq_take.mp hpre
            rw [List.take_of_length_le (by simp [a, SC.Phi.K4.chainPath]; omega)] at h1
            exact hne h1))
      simpa only [show 6 * r0 = 24 * D0.small hd ε by dsimp only [r0]; ring] using h1
    exact ⟨hb_k T₁ σ₁ hmn₁, hb_k T₂ σ₂ hmn₂⟩
  have hδ_diff : ∀ k ∈ range l, |δ₁ k - δ₂ k| ≤
      272 * (|tv T₁ σ₁ (SC.Phi.K4.chainPath J (k + 1)) - tv T₂ σ₂ (SC.Phi.K4.chainPath J (k + 1))| +
        |tvO T₁ σ₁ a (pN n) (SC.Phi.K4.chainPath J (k + 1)) -
          tvO T₂ σ₂ a (pN n) (SC.Phi.K4.chainPath J (k + 1))| +
        ∑ i ∈ univ.erase (J k),
          |tv T₁ σ₁ (SC.Phi.K4.chainPath J k ++ [i]) - tv T₂ σ₂ (SC.Phi.K4.chainPath J k ++ [i])|) := by
    intro k hk
    have hkl := mem_range.mp hk
    exact divStep_diff_le hd hr0 hr100 _ _ (J k) _ _ _ _
      (fun i _ => hball T₁ σ₁ hmn₁ none (fun _ _ he => by cases he) _ (by simp [SC.Phi.K4.chainPath]; omega)
        (fun _ _ he => by cases he))
      (fun i _ => hball T₂ σ₂ hmn₂ none (fun _ _ he => by cases he) _ (by simp [SC.Phi.K4.chainPath]; omega)
        (fun _ _ he => by cases he))
      (hball T₁ σ₁ hmn₁ none (fun _ _ he => by cases he) _ (by simp [SC.Phi.K4.chainPath]; omega)
        (fun _ _ he => by cases he))
      (hball T₁ σ₁ hmn₁ (some (a, pN n)) (fun _ _ he => (Prod.mk.inj (Option.some.inj he)).2.symm)
        _ (by simp [SC.Phi.K4.chainPath]; omega)
        (fun a' _ he ⟨hpre, hne⟩ => by
          obtain rfl := (Prod.mk.inj (Option.some.inj he)).1
          have hlen := hpre.length_le; simp [a, SC.Phi.K4.chainPath] at hlen
          have h1 := List.prefix_iff_eq_take.mp hpre
          rw [List.take_of_length_le (by simp [a, SC.Phi.K4.chainPath]; omega)] at h1
          exact hne h1))
      (hball T₂ σ₂ hmn₂ none (fun _ _ he => by cases he) _ (by simp [SC.Phi.K4.chainPath]; omega)
        (fun _ _ he => by cases he))
      (hball T₂ σ₂ hmn₂ (some (a, pN n)) (fun _ _ he => (Prod.mk.inj (Option.some.inj he)).2.symm)
        _ (by simp [SC.Phi.K4.chainPath]; omega)
        (fun a' _ he ⟨hpre, hne⟩ => by
          obtain rfl := (Prod.mk.inj (Option.some.inj he)).1
          have hlen := hpre.length_le; simp [a, SC.Phi.K4.chainPath] at hlen
          have h1 := List.prefix_iff_eq_take.mp hpre
          rw [List.take_of_length_le (by simp [a, SC.Phi.K4.chainPath]; omega)] at h1
          exact hne h1))
  -- Product telescope: `|∏_{k<l} δ₁ k - ∏_{k<l} δ₂ k| ≤ M^(l-1) * ∑_{k<l} |δ₁ k - δ₂ k|`
  have hM0 : 0 ≤ M := by positivity
  have hprod_diff : ∀ m : ℕ, (∀ k ∈ range m, |δ₁ k| ≤ M ∧ |δ₂ k| ≤ M) →
      |∏ k ∈ range m, δ₁ k - ∏ k ∈ range m, δ₂ k| ≤
        M ^ (m - 1) * ∑ k ∈ range m, |δ₁ k - δ₂ k| := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.sum_range_succ]
      have hsplit : (∏ k ∈ range m, δ₁ k) * δ₁ m - (∏ k ∈ range m, δ₂ k) * δ₂ m =
          (∏ k ∈ range m, δ₁ k) * (δ₁ m - δ₂ m) + (∏ k ∈ range m, δ₁ k - ∏ k ∈ range m, δ₂ k) * δ₂ m := by ring
      rw [hsplit]
      have hp1 : |∏ k ∈ range m, δ₁ k| ≤ M ^ m := by
        rw [Finset.abs_prod]
        calc ∏ k ∈ range m, |δ₁ k| ≤ ∏ _k ∈ range m, M :=
              prod_le_prod₀ (fun _ _ => abs_nonneg _) fun k hk =>
                (hm k (mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hk)))).1
          _ = M ^ m := by rw [prod_const, card_range]
      have hm2 : |δ₂ m| ≤ M := (hm m (mem_range.mpr (Nat.lt_succ_self m))).2
      have hih := ih fun k hk => hm k (mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hk)))
      cases m with
      | zero =>
        simp only [range_zero, prod_empty, one_mul, sub_self, zero_mul, add_zero, sum_empty,
          zero_add, Nat.sub_self, pow_zero, le_rfl]
      | succ m' =>
        simp only [Nat.add_sub_cancel] at hih ⊢
        calc |(∏ k ∈ range (m' + 1), δ₁ k) * (δ₁ (m' + 1) - δ₂ (m' + 1)) +
                (∏ k ∈ range (m' + 1), δ₁ k - ∏ k ∈ range (m' + 1), δ₂ k) * δ₂ (m' + 1)|
            ≤ |∏ k ∈ range (m' + 1), δ₁ k| * |δ₁ (m' + 1) - δ₂ (m' + 1)| +
                |∏ k ∈ range (m' + 1), δ₁ k - ∏ k ∈ range (m' + 1), δ₂ k| * |δ₂ (m' + 1)| := by
              rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
          _ ≤ M ^ (m' + 1) * |δ₁ (m' + 1) - δ₂ (m' + 1)| +
                (M ^ m' * ∑ k ∈ range (m' + 1), |δ₁ k - δ₂ k|) * M :=
              add_le_add (mul_le_mul_of_nonneg_right hp1 (abs_nonneg _))
                (mul_le_mul hih hm2 (abs_nonneg _) (mul_nonneg (pow_nonneg hM0 _) (sum_nonneg fun _ _ => abs_nonneg _)))
          _ = M ^ (m' + 1) * ((∑ k ∈ range (m' + 1), |δ₁ k - δ₂ k|) + |δ₁ (m' + 1) - δ₂ (m' + 1)|) := by
              rw [pow_succ]; ring
  have hp1_l : |∏ k ∈ range l, δ₁ k| ≤ M ^ l := by
    rw [Finset.abs_prod]
    calc ∏ k ∈ range l, |δ₁ k| ≤ ∏ _k ∈ range l, M :=
          prod_le_prod₀ (fun _ _ => abs_nonneg _) fun k hk => (hδ_le k hk).1
      _ = M ^ l := by rw [prod_const, card_range]
  have hta2_le : |tv T₂ σ₂ a - pN n| ≤ 1 := by
    have ha2 := hball T₂ σ₂ hmn₂ none (fun _ _ he => by cases he) a (by simp [a, SC.Phi.K4.chainPath])
      (fun _ _ he => by cases he)
    unfold InBall at ha2
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at ha2
    exact ha2.trans (by rw [div_le_one hd0]; linarith only [hr100, hd2])
  have hM_le_dp : M ^ l ≤ dpow n ((1 - epsZ8 hd ε / 2) * (l : ℝ)) := by
    have hpow : dpow n ((1 - epsZ8 hd ε / 2) * (l : ℝ)) = dpow n (1 - epsZ8 hd ε / 2) ^ l := by
      unfold dpow; rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le]; congr 1; ring
    rw [hpow]
    exact pow_le_pow_left₀ hM0 (exp_24_small_div_d_le_dpow hd ε h) l
  have hM_pred : M ^ (l - 1) ≤ ((n + 1 : ℕ) : ℝ) * M ^ l := by
    cases l with
    | zero => simp
    | succ l' =>
      rw [Nat.add_sub_cancel, pow_succ]
      have hM_ge : 1 / ((n + 1 : ℕ) : ℝ) ≤ M := by
        dsimp only [M]
        exact div_le_div_of_nonneg_right (Real.one_le_exp (mul_nonneg (by norm_num) (D0.small_pos hd h).le)) hd0.le
      have h1 : 1 ≤ ((n + 1 : ℕ) : ℝ) * M := by
        have := mul_le_mul_of_nonneg_left hM_ge hd0.le
        rwa [mul_one_div_cancel hd0.ne'] at this
      calc M ^ l' = 1 * M ^ l' := (one_mul _).symm
        _ ≤ (((n + 1 : ℕ) : ℝ) * M) * M ^ l' := mul_le_mul_of_nonneg_right h1 (pow_nonneg hM0 _)
        _ = ((n + 1 : ℕ) : ℝ) * (M ^ l' * M) := by ring
  -- Bound `∑_{k < l} |δ₁ k - δ₂ k|` using `sum_tvO_diff_chain_le`
  have hsum_δ : ∑ k ∈ range l, |δ₁ k - δ₂ k| ≤
      272 * 3 * ∑ k ∈ range l,
        (|tv T₁ σ₁ (SC.Phi.K4.chainPath J (k + 1)) - tv T₂ σ₂ (SC.Phi.K4.chainPath J (k + 1))| +
          ∑ i ∈ univ.erase (J k),
            |tv T₁ σ₁ (SC.Phi.K4.chainPath J k ++ [i]) - tv T₂ σ₂ (SC.Phi.K4.chainPath J k ++ [i])|) := by
    have h1 := sum_le_sum hδ_diff
    rw [← Finset.mul_sum] at h1
    refine h1.trans ?_
    have htvO : ∑ k ∈ range l, |tvO T₁ σ₁ a (pN n) (SC.Phi.K4.chainPath J (k + 1)) -
          tvO T₂ σ₂ a (pN n) (SC.Phi.K4.chainPath J (k + 1))| ≤
        2 * ∑ j ∈ range l, ∑ i ∈ univ.erase (J j),
          |tv T₁ σ₁ (SC.Phi.K4.chainPath J j ++ [i]) - tv T₂ σ₂ (SC.Phi.K4.chainPath J j ++ [i])| := by
      have hshift : ∑ k ∈ range l, |tvO T₁ σ₁ a (pN n) (SC.Phi.K4.chainPath J (k + 1)) -
            tvO T₂ σ₂ a (pN n) (SC.Phi.K4.chainPath J (k + 1))| ≤
          ∑ k ∈ range (l + 1), |tvO T₁ σ₁ a (pN n) (SC.Phi.K4.chainPath J k) -
            tvO T₂ σ₂ a (pN n) (SC.Phi.K4.chainPath J k)| := by
        rw [Finset.sum_range_succ']; linarith only [abs_nonneg (tvO T₁ σ₁ a (pN n) (SC.Phi.K4.chainPath J 0) -
          tvO T₂ σ₂ a (pN n) (SC.Phi.K4.chainPath J 0))]
      exact hshift.trans (sum_tvO_diff_chain_le hd ε h T₁ T₂ σ₁ σ₂ J l hmn₁ hmn₂)
    simp_rw [Finset.sum_add_distrib]
    have hnn1 : 0 ≤ ∑ k ∈ range l, |tv T₁ σ₁ (SC.Phi.K4.chainPath J (k + 1)) -
        tv T₂ σ₂ (SC.Phi.K4.chainPath J (k + 1))| := sum_nonneg fun _ _ => abs_nonneg _
    linarith only [htvO, hnn1]
  -- Combine both pieces of `(t_a(1) - pN) ∏ δ₁ - (t_a(2) - pN) ∏ δ₂`
  have hsplit : (tv T₁ σ₁ a - pN n) * ∏ k ∈ range l, δ₁ k -
      (tv T₂ σ₂ a - pN n) * ∏ k ∈ range l, δ₂ k =
      (tv T₁ σ₁ a - tv T₂ σ₂ a) * ∏ k ∈ range l, δ₁ k +
      (tv T₂ σ₂ a - pN n) * (∏ k ∈ range l, δ₁ k - ∏ k ∈ range l, δ₂ k) := by ring
  rw [hsplit]
  have hA : |(tv T₁ σ₁ a - tv T₂ σ₂ a) * ∏ k ∈ range l, δ₁ k| ≤
      M ^ l * |tv T₁ σ₁ a - tv T₂ σ₂ a| := by
    rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right hp1_l (abs_nonneg _)
  have hB : |(tv T₂ σ₂ a - pN n) * (∏ k ∈ range l, δ₁ k - ∏ k ∈ range l, δ₂ k)| ≤
      272 * 3 * ((n + 1 : ℕ) : ℝ) * M ^ l *
        ∑ k ∈ range l,
          (|tv T₁ σ₁ (SC.Phi.K4.chainPath J (k + 1)) - tv T₂ σ₂ (SC.Phi.K4.chainPath J (k + 1))| +
            ∑ i ∈ univ.erase (J k),
              |tv T₁ σ₁ (SC.Phi.K4.chainPath J k ++ [i]) - tv T₂ σ₂ (SC.Phi.K4.chainPath J k ++ [i])|) := by
    rw [abs_mul]
    have hpd := hprod_diff l hδ_le
    calc |tv T₂ σ₂ a - pN n| * |∏ k ∈ range l, δ₁ k - ∏ k ∈ range l, δ₂ k|
        ≤ 1 * (M ^ (l - 1) * ∑ k ∈ range l, |δ₁ k - δ₂ k|) :=
          mul_le_mul hta2_le hpd (abs_nonneg _) zero_le_one
      _ = M ^ (l - 1) * ∑ k ∈ range l, |δ₁ k - δ₂ k| := one_mul _
      _ ≤ (((n + 1 : ℕ) : ℝ) * M ^ l) * (272 * 3 * ∑ k ∈ range l, _) :=
          mul_le_mul hM_pred hsum_δ (sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
      _ = _ := by ring
  have hSum_nn : 0 ≤ ∑ k ∈ range l,
      (|tv T₁ σ₁ (SC.Phi.K4.chainPath J (k + 1)) - tv T₂ σ₂ (SC.Phi.K4.chainPath J (k + 1))| +
        ∑ i ∈ univ.erase (J k),
          |tv T₁ σ₁ (SC.Phi.K4.chainPath J k ++ [i]) - tv T₂ σ₂ (SC.Phi.K4.chainPath J k ++ [i])|) :=
    sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (sum_nonneg fun _ _ => abs_nonneg _)
  have hcomb : |(tv T₁ σ₁ a - tv T₂ σ₂ a) * ∏ k ∈ range l, δ₁ k +
      (tv T₂ σ₂ a - pN n) * (∏ k ∈ range l, δ₁ k - ∏ k ∈ range l, δ₂ k)| ≤
      (1 + 272 * 3 * ((n + 1 : ℕ) : ℝ)) * M ^ l *
        (|tv T₁ σ₁ a - tv T₂ σ₂ a| + ∑ k ∈ range l,
          (|tv T₁ σ₁ (SC.Phi.K4.chainPath J (k + 1)) - tv T₂ σ₂ (SC.Phi.K4.chainPath J (k + 1))| +
            ∑ i ∈ univ.erase (J k),
              |tv T₁ σ₁ (SC.Phi.K4.chainPath J k ++ [i]) - tv T₂ σ₂ (SC.Phi.K4.chainPath J k ++ [i])|)) := by
    let Sdiff : ℝ := ∑ k ∈ range l,
      (|tv T₁ σ₁ (SC.Phi.K4.chainPath J (k + 1)) - tv T₂ σ₂ (SC.Phi.K4.chainPath J (k + 1))| +
        ∑ i ∈ univ.erase (J k),
          |tv T₁ σ₁ (SC.Phi.K4.chainPath J k ++ [i]) - tv T₂ σ₂ (SC.Phi.K4.chainPath J k ++ [i])|)
    have htri := abs_add_le ((tv T₁ σ₁ a - tv T₂ σ₂ a) * ∏ k ∈ range l, δ₁ k)
      ((tv T₂ σ₂ a - pN n) * (∏ k ∈ range l, δ₁ k - ∏ k ∈ range l, δ₂ k))
    have h1 : M ^ l * |tv T₁ σ₁ a - tv T₂ σ₂ a| ≤
        (1 + 272 * 3 * ((n + 1 : ℕ) : ℝ)) * M ^ l * |tv T₁ σ₁ a - tv T₂ σ₂ a| := by
      have : 0 ≤ 272 * 3 * ((n + 1 : ℕ) : ℝ) * M ^ l * |tv T₁ σ₁ a - tv T₂ σ₂ a| := by positivity
      linarith only [this]
    have h2 : 272 * 3 * ((n + 1 : ℕ) : ℝ) * M ^ l * Sdiff ≤
        (1 + 272 * 3 * ((n + 1 : ℕ) : ℝ)) * M ^ l * Sdiff := by
      have : 0 ≤ M ^ l * Sdiff := mul_nonneg (pow_nonneg hM0 _) hSum_nn
      linarith only [this]
    change _ ≤ (1 + 272 * 3 * ((n + 1 : ℕ) : ℝ)) * M ^ l * (|tv T₁ σ₁ a - tv T₂ σ₂ a| + Sdiff)
    change |(tv T₂ σ₂ a - pN n) * (∏ k ∈ range l, δ₁ k - ∏ k ∈ range l, δ₂ k)| ≤
      272 * 3 * ((n + 1 : ℕ) : ℝ) * M ^ l * Sdiff at hB
    linarith only [htri, hA, hB, h1, h2]
  exact hcomb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hM_le_dp (by positivity))
    (add_nonneg (abs_nonneg _) hSum_nn))

/-! ### Block transfer `bA` and product `k3Q` perturbation -/

/-- Uniform norm and difference bound for `bA` at a single regular block root `v` (reused by both
`(U6)` and `(U1)`). -/
theorem bA_abs_and_diff_le (hd : 2 ≤ n + 1) (ε : ℝ) (h : 0 < ε)
    (T₁ T₂ : PTree n) (ov : Option (Pos n × ℝ)) (hpa : ∀ a pa, ov = some (a, pa) → pa = pN n)
    (σu : Bool) (σ₁ σ₂ : Pos n → Bool) (v s : Pos n)
    (hs : s.length = D0.len (n + 1) (D0.small hd ε))
    (hmn₁ : v.length + D0.len (n + 1) (D0.small hd ε) +
      ConcreteCA1.L.bblkT (n + 1) (D0.small hd ε) + 1 ≤ T₁.mn)
    (hmn₂ : v.length + D0.len (n + 1) (D0.small hd ε) +
      ConcreteCA1.L.bblkT (n + 1) (D0.small hd ε) + 1 ≤ T₂.mn)
    (hnb : ∀ s' : Pos n, s'.length = D0.len (n + 1) (D0.small hd ε) → NotBelowOv ov (v ++ s'))
    (hσ : ∀ p : Pos n, p.length ≤ v.length + D0.len (n + 1) (D0.small hd ε) → σ₁ p = σ₂ p) :
    let Lblk := D0.len (n + 1) (D0.small hd ε)
    |bA Lblk T₁ ov σu σ₁ v s| ≤ dpow n ((1 - epsZ8 hd ε / 2) * (Lblk : ℝ)) ∧
    |bA Lblk T₂ ov σu σ₂ v s| ≤ dpow n ((1 - epsZ8 hd ε / 2) * (Lblk : ℝ)) ∧
    |bA Lblk T₁ ov σu σ₁ v s - bA Lblk T₂ ov σu σ₂ v s| ≤
      64 * ((n + 1 : ℕ) : ℝ) * (Lblk : ℝ) * dpow n ((1 - epsZ8 hd ε / 2) * (Lblk : ℝ)) *
        ∑ s' ∈ leaves (PTree.full Lblk : PTree n),
          |tf T₁ σ₁ ov (v ++ s') - tf T₂ σ₂ ov (v ++ s')| := by
  dsimp only
  let Lblk := D0.len (n + 1) (D0.small hd ε)
  let b := ConcreteCA1.L.bblkT (n + 1) (D0.small hd ε)
  let r0 := 4 * D0.small hd ε
  have hd2 : (2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by linarith only [hd2]
  have hb1 : 1 ≤ b := le_trans (by decide : 1 ≤ 2) (ConcreteCA1.L.blocks_pos (n + 1) (D0.small hd ε)).2
  have hr0 : 0 ≤ r0 := mul_nonneg (by norm_num) (D0.small_pos hd h).le
  have hr100 : r0 ≤ 1 / 100 := four_small_le_100 hd ε h
  have hpar_eq : parS σu σ₁ v = parS σu σ₂ v := by
    unfold parS
    split_ifs with hv0
    · rfl
    · exact hσ v.dropLast (by rw [List.length_dropLast]; omega)
  by_cases hpar : parS σu σ₁ v = true
  · have hpar2 : parS σu σ₂ v = true := hpar_eq ▸ hpar
    simp only [bA, hpar, hpar2, ↓reduceIte, abs_zero, sub_self]
    exact ⟨dpow_nonneg _ _, dpow_nonneg _ _,
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hd0.le) (Nat.cast_nonneg _))
        (dpow_nonneg _ _)) (sum_nonneg fun _ _ => abs_nonneg _)⟩
  · have hpar1 : parS σu σ₁ v = false := Bool.eq_false_iff.mpr hpar
    have hpar2 : parS σu σ₂ v = false := hpar_eq ▸ hpar1
    simp only [bA, hpar1, hpar2, Bool.false_eq_true, ↓reduceIte]
    -- `τ₁` and `τ₂` agree on depth `≤ Lblk`
    have hτ_eq : ∀ (h0 : ℕ) (t : Pos n → ℝ) (τ₁ τ₂ : Pos n → Bool) (s0 : Pos n),
        s0.length = h0 → (∀ p : Pos n, p.length ≤ h0 → τ₁ p = τ₂ p) →
        blkA (𝕜 := ℝ) h0 t τ₁ s0 = blkA (𝕜 := ℝ) h0 t τ₂ s0 := by
      intro h0
      induction h0 with
      | zero => intro t τ₁ τ₂ s0 hs0 _; cases s0 <;> simp [blkA] at hs0 ⊢
      | succ h0 ih =>
        intro t τ₁ τ₂ s0 hs0 hτ
        cases s0 with
        | nil => simp at hs0
        | cons j s' =>
          have hs' : s'.length = h0 := by simpa using hs0
          simp only [blkA]
          have hfv_eq : ∀ (f1 f2 : Pos n → Bool), (∀ p : Pos n, p.length = h0 → f1 p = f2 p) →
              fullV (𝕜 := ℝ) h0 (fun δ => bK (f1 δ)) = fullV (𝕜 := ℝ) h0 (fun δ => bK (f2 δ)) := by
            intro f1 f2 hf
            have hgen : ∀ (m0 : ℕ) (g1 g2 : Pos n → ℝ), (∀ p, p.length = m0 → g1 p = g2 p) →
                fullV (𝕜 := ℝ) m0 g1 = fullV (𝕜 := ℝ) m0 g2 := by
              intro m0; induction m0 with
              | zero => intro g1 g2 hg; exact hg [] rfl
              | succ m0 ihm =>
                intro g1 g2 hg; simp only [fullV]; congr 1; funext i
                exact ihm _ _ fun p hp => hg (i :: p) (by simp [hp])
            exact hgen h0 _ _ fun p hp => by rw [hf p hp]
          have hk2_eq : k2F (𝕜 := ℝ) h0 t τ₁ j (j :: s') = k2F (𝕜 := ℝ) h0 t τ₂ j (j :: s') := by
            unfold k2F hK
            congr 2
            · congr 1; funext k
              congr 2; exact hfv_eq _ _ fun p hp => hτ (k :: p) (by simp [hp])
            · congr 2; funext k
              congr 2
              exact hfv_eq _ _ fun p hp => by
                by_cases he : k :: p = j :: s'
                · simp [Function.update, he]
                · simp [Function.update, he, hτ (k :: p) (by simp [hp])]
          rw [hk2_eq, ih _ _ _ s' hs' fun p hp => hτ (j :: p) (by simp; omega)]
    let t₁R : Pos n → ℝ := fun γ => tf T₁ σ₁ ov (v ++ γ)
    let t₂R : Pos n → ℝ := fun γ => tf T₂ σ₂ ov (v ++ γ)
    let τ : Pos n → Bool := fun γ => σ₁ (v ++ γ)
    have hblk2_eq : blkA (𝕜 := ℝ) Lblk t₂R (fun γ => σ₂ (v ++ γ)) s = blkA (𝕜 := ℝ) Lblk t₂R τ s :=
      hτ_eq Lblk t₂R _ _ s hs fun p hp => (hσ (v ++ p) (by simp; omega)).symm
    rw [hblk2_eq]
    have hfullV_sand : ∀ (T : PTree n) (σ : Pos n → Bool),
        v.length + Lblk + b + 1 ≤ T.mn → ∀ (k : ℕ) (p : Pos n), p.length + k = Lblk →
        InBall n r0 (fullV (𝕜 := ℂ) k (fun δ => ((tf T σ ov (v ++ (p ++ δ)) : ℝ) : ℂ))) := by
      intro T σ hmn k p hpk
      have hreal : fullV (𝕜 := ℂ) k (fun δ => ((tf T σ ov (v ++ (p ++ δ)) : ℝ) : ℂ)) =
          ((fullV (𝕜 := ℝ) k (fun δ => tf T σ ov (v ++ (p ++ δ))) : ℝ) : ℂ) := by
        have hgen : ∀ (m0 : ℕ) (g : Pos n → ℝ),
            fullV (𝕜 := ℂ) m0 (fun δ => (g δ : ℂ)) = ((fullV (𝕜 := ℝ) m0 g : ℝ) : ℂ) := by
          intro m0; induction m0 with
          | zero => intro g; rfl
          | succ m0 ihm =>
            intro g; simp only [fullV, ihm]; unfold psiK; push_cast; rfl
        exact hgen k _
      rw [hreal]
      refine sandI_inBall hd ε h (fullV_mem_sandI hd hb1 k _ fun s' hs' => ?_)
      have hlen : (p ++ s').length = Lblk := by simp [hs', hpk]
      obtain ⟨st, hst, hstmn⟩ := sub_some_of_lt_mn T (v ++ (p ++ s')) (by simp [hlen]; omega)
      exact tf_mem_sandB hd hb1 T σ ov hpa (v ++ (p ++ s')) (hnb _ hlen) st hst (by simp [hlen] at hstmn; omega)
    have hblk_cast : ∀ (t : Pos n → ℝ),
        blkA (𝕜 := ℂ) Lblk (fun γ => (t γ : ℂ)) τ s = ((blkA (𝕜 := ℝ) Lblk t τ s : ℝ) : ℂ) := by
      have hgen : ∀ (h0 : ℕ) (t : Pos n → ℝ) (τ0 : Pos n → Bool) (s0 : Pos n),
          blkA (𝕜 := ℂ) h0 (fun γ => (t γ : ℂ)) τ0 s0 = ((blkA (𝕜 := ℝ) h0 t τ0 s0 : ℝ) : ℂ) := by
        intro h0; induction h0 with
        | zero => intro t τ0 s0; cases s0 <;> simp [blkA]
        | succ h0 ih =>
          intro t τ0 s0; cases s0 with
          | nil => simp [blkA]
          | cons j s' =>
            simp only [blkA, ih]
            have hfv : ∀ (m0 : ℕ) (g : Pos n → ℝ),
                fullV (𝕜 := ℂ) m0 (fun δ => (g δ : ℂ)) = ((fullV (𝕜 := ℝ) m0 g : ℝ) : ℂ) := by
              intro m0; induction m0 with
              | zero => intro g; rfl
              | succ m0 ihm => intro g; simp only [fullV, ihm]; unfold psiK; push_cast; rfl
            have hfv_b : ∀ (m0 : ℕ) (g : Pos n → Bool),
                fullV (𝕜 := ℂ) m0 (fun δ => bK (g δ)) = ((fullV (𝕜 := ℝ) m0 (fun δ => bK (g δ)) : ℝ) : ℂ) := by
              intro m0 g
              have : (fun δ => (bK (𝕜 := ℂ) (g δ))) = fun δ => ((bK (𝕜 := ℝ) (g δ) : ℝ) : ℂ) := by
                funext δ; cases g δ <;> simp [bK]
              rw [this, hfv]
            have hk2 : k2F (𝕜 := ℂ) h0 (fun γ => (t γ : ℂ)) τ0 j (j :: s') =
                ((k2F (𝕜 := ℝ) h0 t τ0 j (j :: s') : ℝ) : ℂ) := by
              unfold k2F hK
              simp_rw [hfv, hfv_b]
              push_cast; rfl
            rw [hk2]; push_cast; rfl
      exact fun t => hgen Lblk t τ s
    have hball_A : ∀ k < Lblk,
        InBall n r0 (fullV (𝕜 := ℂ) (Lblk - k) (fun δ => (t₁R (s.take k ++ δ) : ℂ))) ∧
        InBall n r0 (fullV (𝕜 := ℂ) (Lblk - k) (fun δ => (t₂R (s.take k ++ δ) : ℂ))) ∧
        ∀ i : Fin (n + 1),
          InBall n r0 (fullV (𝕜 := ℂ) (Lblk - 1 - k) (fun δ => (t₁R (s.take k ++ i :: δ) : ℂ))) ∧
          InBall n r0 (fullV (𝕜 := ℂ) (Lblk - 1 - k) (fun δ => (t₂R (s.take k ++ i :: δ) : ℂ))) := by
      intro k hk
      have htk : (s.take k).length = k := by rw [List.length_take, hs, min_eq_left hk.le]
      refine ⟨hfullV_sand T₁ σ₁ hmn₁ (Lblk - k) (s.take k) (by omega),
        hfullV_sand T₂ σ₂ hmn₂ (Lblk - k) (s.take k) (by omega), fun i => ?_⟩
      have h1 := hfullV_sand T₁ σ₁ hmn₁ (Lblk - 1 - k) (s.take k ++ [i]) (by simp [htk]; omega)
      have h2 := hfullV_sand T₂ σ₂ hmn₂ (Lblk - 1 - k) (s.take k ++ [i]) (by simp [htk]; omega)
      simpa only [List.append_assoc, List.singleton_append] using And.intro h1 h2
    obtain ⟨hA1, hAdiff⟩ := blkA_ball_bounds hd hr0 hr100 Lblk
      (fun γ => (t₁R γ : ℂ)) (fun γ => (t₂R γ : ℂ)) τ s hs hball_A
    obtain ⟨hA2, _⟩ := blkA_ball_bounds hd hr0 hr100 Lblk
      (fun γ => (t₂R γ : ℂ)) (fun γ => (t₁R γ : ℂ)) τ s hs fun k hk =>
        ⟨(hball_A k hk).2.1, (hball_A k hk).1, fun i => ⟨((hball_A k hk).2.2 i).2, ((hball_A k hk).2.2 i).1⟩⟩
    have hneut := blkA_neutral_le_dpow hd ε h τ s hs
    have hrate := blkA_rate_le_of_rate hd ε h (small_150_le_epsZ8_log hd ε h) Lblk
    have hexp_le : Real.exp (12 * r0 * (Lblk : ℝ)) * |blkA (𝕜 := ℝ) Lblk (fun _ => pN n) τ s| ≤
        dpow n ((1 - epsZ8 hd ε / 2) * (Lblk : ℝ)) := by
      have hr45 : 12 * r0 * (Lblk : ℝ) ≤ 12 * (5 * D0.small hd ε) * (Lblk : ℝ) := by
        have hs0 := (D0.small_pos hd h).le
        dsimp only [r0]; nlinarith only [hs0, Nat.cast_nonneg (α := ℝ) Lblk]
      calc Real.exp (12 * r0 * (Lblk : ℝ)) * |blkA (𝕜 := ℝ) Lblk (fun _ => pN n) τ s|
          ≤ Real.exp (12 * (5 * D0.small hd ε) * (Lblk : ℝ)) *
              dpow n (ConcreteCA1.L.alphaK5T (n + 1) (D0.small hd ε) * (Lblk : ℝ)) :=
            mul_le_mul (Real.exp_le_exp.mpr hr45) hneut (abs_nonneg _) (Real.exp_pos _).le
        _ ≤ dpow n ((1 - epsZ8 hd ε / 2) * (Lblk : ℝ)) := hrate
    rw [hblk_cast t₁R, Complex.norm_real, Real.norm_eq_abs] at hA1
    rw [hblk_cast t₂R, Complex.norm_real, Real.norm_eq_abs] at hA2
    rw [hblk_cast t₁R, hblk_cast t₂R, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hAdiff
    refine ⟨hA1.trans hexp_le, hA2.trans hexp_le, ?_⟩
    -- Bound the inner `∑ k ∈ range Lblk` via `fullV_lip_ball`
    have hM_le1 : Real.exp (6 * r0) / ((n + 1 : ℕ) : ℝ) ≤ 1 := by
      have h1 : Real.exp (6 * r0) ≤ 2 := by
        have h6nn : 0 ≤ 6 * r0 := mul_nonneg (by norm_num) hr0
        have h6 : 6 * r0 ≤ 1 / 10 := by linarith only [hr100]
        have h2 := Real.exp_bound (x := 6 * r0) (n := 1)
          (by rw [abs_of_nonneg h6nn]; linarith only [h6]) (by decide)
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial,
          pow_zero, pow_one, zero_add, Nat.cast_one, div_one,
          abs_of_nonneg h6nn, Nat.succ_eq_add_one] at h2
        norm_num at h2; linarith only [(abs_le.mp h2).2, h6]
      rw [div_le_one hd0]; linarith only [h1, hd2]
    have hfv_le : ∀ (m0 : ℕ) (p : Pos n), p.length + m0 = Lblk →
        ‖fullV (𝕜 := ℂ) m0 (fun δ => (t₁R (p ++ δ) : ℂ)) -
          fullV (𝕜 := ℂ) m0 (fun δ => (t₂R (p ++ δ) : ℂ))‖ ≤
        ∑ s' ∈ leaves (PTree.full Lblk : PTree n), |t₁R s' - t₂R s'| := by
      intro m0 p hpm
      have hlip := fullV_lip_ball hd hr0 hr100 m0
        (fun δ => (t₁R (p ++ δ) : ℂ)) (fun δ => (t₂R (p ++ δ) : ℂ)) fun k0 q0 hkq => by
          have h1 := hfullV_sand T₁ σ₁ hmn₁ k0 (p ++ q0) (by simp; omega)
          have h2 := hfullV_sand T₂ σ₂ hmn₂ k0 (p ++ q0) (by simp; omega)
          simpa only [List.append_assoc] using And.intro h1 h2
      have hpow1 : (Real.exp (6 * r0) / ((n + 1 : ℕ) : ℝ)) ^ m0 ≤ 1 :=
        pow_le_one₀ (by positivity) hM_le1
      have hsub : (leaves (PTree.full m0 : PTree n)).image (fun δ => p ++ δ) ⊆
          leaves (PTree.full Lblk : PTree n) := by
        intro s' hs'
        obtain ⟨δ, hδ, rfl⟩ := mem_image.mp hs'
        rw [SC.Proj.mem_leaves_full] at hδ ⊢
        simp [hδ, hpm]
      calc ‖fullV (𝕜 := ℂ) m0 (fun δ => (t₁R (p ++ δ) : ℂ)) -
              fullV (𝕜 := ℂ) m0 (fun δ => (t₂R (p ++ δ) : ℂ))‖
          ≤ 1 * ∑ δ ∈ leaves (PTree.full m0 : PTree n), ‖(t₁R (p ++ δ) : ℂ) - (t₂R (p ++ δ) : ℂ)‖ :=
            hlip.trans (mul_le_mul_of_nonneg_right hpow1 (sum_nonneg fun _ _ => norm_nonneg _))
        _ = ∑ δ ∈ leaves (PTree.full m0 : PTree n), |t₁R (p ++ δ) - t₂R (p ++ δ)| := by
            rw [one_mul]; refine sum_congr rfl fun δ _ => ?_
            rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        _ = ∑ s' ∈ (leaves (PTree.full m0 : PTree n)).image (fun δ => p ++ δ), |t₁R s' - t₂R s'| :=
            (Finset.sum_image (f := fun s' => |t₁R s' - t₂R s'|) (fun _ _ _ _ he => List.append_cancel_left he)).symm
        _ ≤ ∑ s' ∈ leaves (PTree.full Lblk : PTree n), |t₁R s' - t₂R s'| :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
    have hsum_k : ∑ k ∈ range Lblk,
        (((n + 1 : ℕ) : ℝ) *
            ‖fullV (𝕜 := ℂ) (Lblk - k) (fun δ => (t₁R (s.take k ++ δ) : ℂ)) -
              fullV (𝕜 := ℂ) (Lblk - k) (fun δ => (t₂R (s.take k ++ δ) : ℂ))‖ +
          ∑ i : Fin (n + 1),
            ‖fullV (𝕜 := ℂ) (Lblk - 1 - k) (fun δ => (t₁R (s.take k ++ i :: δ) : ℂ)) -
              fullV (𝕜 := ℂ) (Lblk - 1 - k) (fun δ => (t₂R (s.take k ++ i :: δ) : ℂ))‖) ≤
        2 * ((n + 1 : ℕ) : ℝ) * (Lblk : ℝ) *
          ∑ s' ∈ leaves (PTree.full Lblk : PTree n), |t₁R s' - t₂R s'| := by
      have hterm : ∀ k ∈ range Lblk,
          (((n + 1 : ℕ) : ℝ) *
              ‖fullV (𝕜 := ℂ) (Lblk - k) (fun δ => (t₁R (s.take k ++ δ) : ℂ)) -
                fullV (𝕜 := ℂ) (Lblk - k) (fun δ => (t₂R (s.take k ++ δ) : ℂ))‖ +
            ∑ i : Fin (n + 1),
              ‖fullV (𝕜 := ℂ) (Lblk - 1 - k) (fun δ => (t₁R (s.take k ++ i :: δ) : ℂ)) -
                fullV (𝕜 := ℂ) (Lblk - 1 - k) (fun δ => (t₂R (s.take k ++ i :: δ) : ℂ))‖) ≤
          2 * ((n + 1 : ℕ) : ℝ) * ∑ s' ∈ leaves (PTree.full Lblk : PTree n), |t₁R s' - t₂R s'| := by
        intro k hk
        have hkl := mem_range.mp hk
        have htk : (s.take k).length = k := by rw [List.length_take, hs, min_eq_left hkl.le]
        have h1 := hfv_le (Lblk - k) (s.take k) (by omega)
        have h2 : ∀ i : Fin (n + 1),
            ‖fullV (𝕜 := ℂ) (Lblk - 1 - k) (fun δ => (t₁R (s.take k ++ i :: δ) : ℂ)) -
              fullV (𝕜 := ℂ) (Lblk - 1 - k) (fun δ => (t₂R (s.take k ++ i :: δ) : ℂ))‖ ≤
            ∑ s' ∈ leaves (PTree.full Lblk : PTree n), |t₁R s' - t₂R s'| := fun i => by
          have := hfv_le (Lblk - 1 - k) (s.take k ++ [i]) (by simp [htk]; omega)
          simpa only [List.append_assoc, List.singleton_append] using this
        have h2s : ∑ i : Fin (n + 1),
            ‖fullV (𝕜 := ℂ) (Lblk - 1 - k) (fun δ => (t₁R (s.take k ++ i :: δ) : ℂ)) -
              fullV (𝕜 := ℂ) (Lblk - 1 - k) (fun δ => (t₂R (s.take k ++ i :: δ) : ℂ))‖ ≤
            ((n + 1 : ℕ) : ℝ) * ∑ s' ∈ leaves (PTree.full Lblk : PTree n), |t₁R s' - t₂R s'| := by
          calc _ ≤ ∑ _i : Fin (n + 1), ∑ s' ∈ leaves (PTree.full Lblk : PTree n), |t₁R s' - t₂R s'| :=
                sum_le_sum fun i _ => h2 i
            _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        have h1m := mul_le_mul_of_nonneg_left h1 hd0.le
        linarith only [h1m, h2s]
      calc _ ≤ ∑ _k ∈ range Lblk, (2 * ((n + 1 : ℕ) : ℝ) *
              ∑ s' ∈ leaves (PTree.full Lblk : PTree n), |t₁R s' - t₂R s'|) := sum_le_sum hterm
        _ = (Lblk : ℝ) * (2 * ((n + 1 : ℕ) : ℝ) *
              ∑ s' ∈ leaves (PTree.full Lblk : PTree n), |t₁R s' - t₂R s'|) := by
            rw [sum_const, card_range, nsmul_eq_mul]
        _ = _ := by ring
    calc |blkA (𝕜 := ℝ) Lblk t₁R τ s - blkA (𝕜 := ℝ) Lblk t₂R τ s|
        ≤ 32 * (Real.exp (12 * r0 * (Lblk : ℝ)) * |blkA (𝕜 := ℝ) Lblk (fun _ => pN n) τ s|) *
            ∑ k ∈ range Lblk, _ := by
          simpa only [mul_assoc] using hAdiff
      _ ≤ 32 * dpow n ((1 - epsZ8 hd ε / 2) * (Lblk : ℝ)) *
            (2 * ((n + 1 : ℕ) : ℝ) * (Lblk : ℝ) *
              ∑ s' ∈ leaves (PTree.full Lblk : PTree n), |t₁R s' - t₂R s'|) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (by norm_num)) hsum_k
            (sum_nonneg fun _ _ => add_nonneg (mul_nonneg hd0.le (norm_nonneg _))
              (sum_nonneg fun _ _ => norm_nonneg _))
            (mul_nonneg (by norm_num) (dpow_nonneg _ _))
      _ = _ := by ring

/-- Perturbation of the transfer product `k3Q` along `a = chainPath J (m0 * Lblk)`. -/
theorem k3Q_diff_le (hd : 2 ≤ n + 1) (ε : ℝ) (h : 0 < ε)
    (T₁ T₂ : PTree n) (isReg₁ isReg₂ : Pos n → Bool)
    (ov : Option (Pos n × ℝ)) (hpa : ∀ a pa, ov = some (a, pa) → pa = pN n)
    (σu : Bool) (σ₁ σ₂ : Pos n → Bool) (a : Pos n) (m0 : ℕ)
    (hal : a.length = m0 * D0.len (n + 1) (D0.small hd ε))
    (hreg₁ : ∀ k < m0, isReg₁ (a.take (k * D0.len (n + 1) (D0.small hd ε))) = true)
    (hreg₂ : ∀ k < m0, isReg₂ (a.take (k * D0.len (n + 1) (D0.small hd ε))) = true)
    (hmn₁ : a.length + ConcreteCA1.L.bblkT (n + 1) (D0.small hd ε) + 1 ≤ T₁.mn)
    (hmn₂ : a.length + ConcreteCA1.L.bblkT (n + 1) (D0.small hd ε) + 1 ≤ T₂.mn)
    (hnb : ∀ k < m0, ∀ s' : Pos n, s'.length = D0.len (n + 1) (D0.small hd ε) →
      NotBelowOv ov (a.take (k * D0.len (n + 1) (D0.small hd ε)) ++ s'))
    (hσ : ∀ p : Pos n, p.length ≤ a.length → σ₁ p = σ₂ p) :
    let Lblk := D0.len (n + 1) (D0.small hd ε)
    |k3Q Lblk T₁ isReg₁ ov σu σ₁ a - k3Q Lblk T₂ isReg₂ ov σu σ₂ a| ≤
      64 * ((n + 1 : ℕ) : ℝ) * (Lblk : ℝ) * dpow n ((1 - epsZ8 hd ε / 2) * (a.length : ℝ)) *
        ∑ k ∈ range m0, ∑ s' ∈ leaves (PTree.full Lblk : PTree n),
          |tf T₁ σ₁ ov (a.take (k * Lblk) ++ s') - tf T₂ σ₂ ov (a.take (k * Lblk) ++ s')| := by
  dsimp only
  let Lblk := D0.len (n + 1) (D0.small hd ε)
  have hL1 : 1 ≤ Lblk := le_trans (by decide : 1 ≤ 8) (le_max_left 8 _)
  have hd0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  rw [SC.Proj.k3Q_prod Lblk hL1 T₁ isReg₁ ov σu σ₁ a m0 hal hreg₁,
    SC.Proj.k3Q_prod Lblk hL1 T₂ isReg₂ ov σu σ₂ a m0 hal hreg₂]
  let f1 : ℕ → ℝ := fun k => bA Lblk T₁ ov σu σ₁ (a.take (k * Lblk)) ((a.take ((k + 1) * Lblk)).drop (k * Lblk))
  let f2 : ℕ → ℝ := fun k => bA Lblk T₂ ov σu σ₂ (a.take (k * Lblk)) ((a.take ((k + 1) * Lblk)).drop (k * Lblk))
  let ρ : ℝ := dpow n ((1 - epsZ8 hd ε / 2) * (Lblk : ℝ))
  let D : ℕ → ℝ := fun k => ∑ s' ∈ leaves (PTree.full Lblk : PTree n),
    |tf T₁ σ₁ ov (a.take (k * Lblk) ++ s') - tf T₂ σ₂ ov (a.take (k * Lblk) ++ s')|
  have hρ0 : 0 ≤ ρ := dpow_nonneg _ _
  have hstep : ∀ k < m0, |f1 k| ≤ ρ ∧ |f2 k| ≤ ρ ∧
      |f1 k - f2 k| ≤ 64 * ((n + 1 : ℕ) : ℝ) * (Lblk : ℝ) * ρ * D k := by
    intro k hk
    have hkl : (k + 1) * Lblk ≤ a.length := by rw [hal]; exact Nat.mul_le_mul_right Lblk hk
    have hkl_add : k * Lblk + Lblk = (k + 1) * Lblk := by ring
    have htk : (a.take (k * Lblk)).length = k * Lblk := by
      rw [List.length_take, min_eq_left (by have := Nat.mul_le_mul_right Lblk hk.le; omega)]
    have hsl : ((a.take ((k + 1) * Lblk)).drop (k * Lblk)).length = Lblk := by
      rw [List.length_drop, List.length_take, min_eq_left hkl]; omega
    exact bA_abs_and_diff_le hd ε h T₁ T₂ ov hpa σu σ₁ σ₂
      (a.take (k * Lblk)) ((a.take ((k + 1) * Lblk)).drop (k * Lblk)) hsl
      (by rw [htk]; omega) (by rw [htk]; omega) (hnb k hk)
      (fun p hp => hσ p (by rw [htk] at hp; omega))
  have htele : ∀ m : ℕ, m ≤ m0 →
      |∏ k ∈ range m, f1 k - ∏ k ∈ range m, f2 k| ≤
        64 * ((n + 1 : ℕ) : ℝ) * (Lblk : ℝ) * ρ ^ m * ∑ k ∈ range m, D k := by
    intro m
    induction m with
    | zero => intro _; simp
    | succ m ih =>
      intro hm
      rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.sum_range_succ]
      have hsplit : (∏ k ∈ range m, f1 k) * f1 m - (∏ k ∈ range m, f2 k) * f2 m =
          (∏ k ∈ range m, f1 k) * (f1 m - f2 m) + (∏ k ∈ range m, f1 k - ∏ k ∈ range m, f2 k) * f2 m := by ring
      rw [hsplit]
      have hp1 : |∏ k ∈ range m, f1 k| ≤ ρ ^ m := by
        rw [Finset.abs_prod]
        calc ∏ k ∈ range m, |f1 k| ≤ ∏ _k ∈ range m, ρ :=
              prod_le_prod₀ (fun _ _ => abs_nonneg _) fun k hk =>
                (hstep k (lt_of_lt_of_le (mem_range.mp hk) (Nat.le_of_succ_le hm))).1
          _ = ρ ^ m := by rw [prod_const, card_range]
      obtain ⟨_, hf2m, hdiffm⟩ := hstep m (Nat.lt_of_succ_le hm)
      have hih := ih (Nat.le_of_succ_le hm)
      calc |(∏ k ∈ range m, f1 k) * (f1 m - f2 m) + (∏ k ∈ range m, f1 k - ∏ k ∈ range m, f2 k) * f2 m|
          ≤ |∏ k ∈ range m, f1 k| * |f1 m - f2 m| + |∏ k ∈ range m, f1 k - ∏ k ∈ range m, f2 k| * |f2 m| := by
            rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
        _ ≤ ρ ^ m * (64 * ((n + 1 : ℕ) : ℝ) * (Lblk : ℝ) * ρ * D m) +
              (64 * ((n + 1 : ℕ) : ℝ) * (Lblk : ℝ) * ρ ^ m * ∑ k ∈ range m, D k) * ρ :=
            add_le_add (mul_le_mul hp1 hdiffm (abs_nonneg _) (pow_nonneg hρ0 _))
              (mul_le_mul hih hf2m (abs_nonneg _) (by positivity))
        _ = 64 * ((n + 1 : ℕ) : ℝ) * (Lblk : ℝ) * ρ ^ (m + 1) * ((∑ k ∈ range m, D k) + D m) := by
            rw [pow_succ]; ring
  have hfin := htele m0 le_rfl
  have hρpow : ρ ^ m0 = dpow n ((1 - epsZ8 hd ε / 2) * (a.length : ℝ)) := by
    dsimp only [ρ]; unfold dpow
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd0.le, hal]
    congr 1; push_cast; ring
  rwa [hρpow] at hfin

end TreePerturb

/-! ## 3. Main `(U6)` Theorem (`u6_diff_bound`) -/

section U6Main

/-- Explicit `(d, ε, h)`-only constant for the `(U6)` `.stop` difference bound. -/
def C_u6 {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (_h : 0 < ε) : ℝ :=
  let Lblk := D0.len d (D0.small hd ε)
  C_la hd ε * (1 + (2 * (1 + 272 * 3 * (d : ℝ)) + 3 * (64 * (d : ℝ) * (Lblk : ℝ))))

lemma C_u6_nonneg {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε) : 0 ≤ C_u6 hd ε h := by
  have := (C_la_pos hd ε).le
  unfold C_u6; dsimp only; positivity

private lemma la_le_g {L Bbuf g : ℕ} (hL : 1 ≤ L) {ω : ℝ} (hω : 0 ≤ ω) :
    la L (lamK ω g Bbuf) ≤ g := by
  by_cases hlam : 1 ≤ lamK ω g Bbuf
  · have hspec := (Probe2Layout.la_spec hL hlam).1
    unfold lamK at hspec
    have h1 : (1 - ω) * (g : ℝ) ≤ (g : ℝ) := by nlinarith only [hω, Nat.cast_nonneg (α := ℝ) g]
    have h2 : (la L (lamK ω g Bbuf) : ℝ) ≤ (g : ℝ) := by
      unfold lamK; linarith only [hspec, h1, Nat.cast_nonneg (α := ℝ) Bbuf]
    exact_mod_cast h2
  · have hzero : ⌊(lamK ω g Bbuf - 1) / (L : ℝ)⌋₊ = 0 :=
      Nat.floor_eq_zero.mpr (by
        have hL0 : (0 : ℝ) < L := by exact_mod_cast hL
        exact (div_lt_one hL0).mpr (by linarith only [hlam, hL0]))
    unfold la; rw [hzero, mul_zero]; exact Nat.zero_le g

private lemma u6_diff_bound_succ {n m : ℕ} (hd : 2 ≤ n + 1) (Q : Quadrature (n + 1) m)
    (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc (n + 1)) (ht : 1 ≤ x.t)
    (w : Word (n + 1) x.t) (hw : (x.P.bareRun w).isSome)
    {η : D6.Sample (plan hd Q ε h) p x} (hgood : SampleGood hd Q ε h p x η)
    (i : D6.Index (n + 1) x.t) (a : D6.Label (n + 1))
    (hphys : D6.physical x w i = some a) (hwgt : D6.weight x w i (some a) ≠ 1)
    (g r : ℕ) (hr : SCStops.Ng (plan hd Q ε h).M (D4.firstLevel (plan hd Q ε h)) g ≤ r) :
    let L₀ := plan hd Q ε h
    let K₀ := D6.Grid L₀ p x
    let draw := D6.observed x L₀ p η
    let D_r := D8.slot x w i r
    let D_r1 := D8.slot x w i (r + 1)
    let pmFn := D6.promote x w draw.status (some a)
    let pm : D8.Dart x → Bool := fun e => pmFn e.1 e.2
    let st_r := D8.marks x D_r (D8.terminals x K₀ D_r none) pm
    let st_r1 := D8.marks x D_r1 (D8.terminals x K₀ D_r1 none) pm
    let T := D6.cut x w i (some a)
    let rp := D6.actual x w L₀ draw.status
    ‖D8.link x K₀ D_r none st_r draw.spin g - D8.link x K₀ D_r1 none st_r1 draw.spin g‖ ≤
      C_u6 hd ε h * thetaR2 hd ε ^ g *
        ∑ wy ∈ T.S.filter (fun wy => wy.length ≤ g),
          |∑ k : Fin 3, SCLevels.rowS x.P.GS (bbOf x.P w) { rp.F with y := fun _ => wy } r (i, k)
            (ConcreteD.bv draw.redraw)| := by
  classical
  dsimp only
  let L₀ := plan hd Q ε h
  let K₀ := D6.Grid L₀ p x
  let draw := D6.observed x L₀ p η
  let D_r := D8.slot x w i r
  let D_r1 := D8.slot x w i (r + 1)
  let pmFn := D6.promote x w draw.status (some a)
  let pm : D8.Dart x → Bool := fun e => pmFn e.1 e.2
  let st_r := D8.marks x D_r (D8.terminals x K₀ D_r none) pm
  let st_r1 := D8.marks x D_r1 (D8.terminals x K₀ D_r1 none) pm
  let T := D6.cut x w i (some a)
  let rp := D6.actual x w L₀ draw.status
  let Δ := ∑ wy ∈ T.S.filter (fun wy => wy.length ≤ g),
    |∑ k : Fin 3, SCLevels.rowS x.P.GS (bbOf x.P w) { rp.F with y := fun _ => wy } r (i, k)
      (ConcreteD.bv draw.redraw)|
  have hΔ0 : 0 ≤ Δ := sum_nonneg fun _ _ => abs_nonneg _
  let Lblk := K₀.Lblk
  let bblk := K₀.bblk
  let Bbuf := K₀.Bbuf
  let ω := K₀.omegaK4
  let D := g + Lblk + bblk + 4
  have h4D : 4 * D + 1 ≤ r := by
    have h1 := four_mul_deep_le_Ng hd Q ε h (g := g) (pad := 0) (Nat.zero_le _)
    dsimp only at h1
    have hD_eq : D = g + 0 + L₀.block.Lblk + L₀.block.bblk + 4 := by
      have hL : Lblk = L₀.block.Lblk := rfl
      have hb : bblk = L₀.block.bblk := rfl
      dsimp only [D]; rw [hL, hb]; omega
    rw [hD_eq]
    exact h1.trans hr
  obtain ⟨u, _, _, _, hcut, _, hbal, _⟩ := physical_cut_adm hd x ht w hw i a hphys hwgt
  rcases truncCut_eq_or_deep hcut hbal h4D with heq | ⟨hmn_r_lay, hmn_r1_lay⟩
  · -- Case 1: `truncCut T r = truncCut T (r + 1)` ⇒ `D_r = D_r1` ⇒ diff = 0!
    have hDeq : D_r = D_r1 := slot_eq_of_truncCut_eq x w i a hphys heq
    have hsteq : st_r = st_r1 := by simp only [st_r, st_r1, hDeq]
    change ‖D8.link x K₀ D_r none st_r draw.spin g - D8.link x K₀ D_r1 none st_r1 draw.spin g‖ ≤ _
    rw [hDeq, hsteq, sub_self, norm_zero]
    exact mul_nonneg (mul_nonneg (C_u6_nonneg hd ε h) (pow_nonneg (thetaR2_pos hd ε).le _)) hΔ0
  · -- Case 2: Both `T0D D_r` and `T0D D_r1` have `mn ≥ D + 1`!
    have hDc_r : D_r.c = truncCut T r := slot_c_eq x w i a hphys r
    have hDc_r1 : D_r1.c = truncCut T (r + 1) := slot_c_eq x w i a hphys (r + 1)
    have hmn_r : D + 1 ≤ (D8.T0D D_r).mn := by unfold D8.T0D; rw [hDc_r]; exact hmn_r_lay
    have hmn_r1 : D + 1 ≤ (D8.T0D D_r1).mn := by unfold D8.T0D; rw [hDc_r1]; exact hmn_r1_lay
    have hpmn_r : D ≤ (promAt (D8.T0D D_r) st_r).mn := by
      have := promAt_mn_ge (D8.T0D D_r) st_r; omega
    have hpmn_r1 : D ≤ (promAt (D8.T0D D_r1) st_r1).mn := by
      have := promAt_mn_ge (D8.T0D D_r1) st_r1; omega
    have hr1 : 1 ≤ r := by omega
    have hDr : D + 1 ≤ r := by omega
    have hL1 : 1 ≤ Lblk := le_trans (by decide : 1 ≤ 8) (le_max_left 8 _)
    have hω0 : 0 ≤ ω := le_min (by norm_num) (div_nonneg (D0.early_pos hd h).le (by
      have := ConcreteCA1.L.log_pos_of_two_le hd; positivity))
    have hla_le : la Lblk (lamK ω g Bbuf) ≤ g := la_le_g hL1 hω0
    have hDu_eq : D_r.u = D_r1.u :=
      (slot_u_eq x w i a hphys r).trans (slot_u_eq x w i a hphys (r + 1)).symm
    let σu : Bool := decide (D_r.u ∈ draw.spin)
    have hσu_eq : decide (D_r1.u ∈ draw.spin) = σu := by rw [← hDu_eq]
    have hσ_agree : ∀ q : Pos n, q.length ≤ D →
        D8.sigTD D_r draw.spin q = D8.sigTD D_r1 draw.spin q := fun q hq =>
      slot_sigTD_agree x w i a hphys draw.spin (by omega)
    let T₁ : PTree n := promAt (D8.T0D D_r) st_r
    let T₂ : PTree n := promAt (D8.T0D D_r1) st_r1
    let σ₁ : Pos n → Bool := D8.sigTD D_r draw.spin
    let σ₂ : Pos n → Bool := D8.sigTD D_r1 draw.spin
    have hT1_mn : D ≤ T₁.mn := hpmn_r
    have hT2_mn : D ≤ T₂.mn := hpmn_r1
    have hLblk_eq : D0.len (n + 1) (D0.small hd ε) = Lblk := rfl
    have hbblk_eq : ConcreteCA1.L.bblkT (n + 1) (D0.small hd ε) = bblk := rfl
    -- `k4case2` is `.a` (if `la = 0`) or `.c` (if `la > 0`), IDENTICAL at `r` and `r + 1`!
    have hcase_eq : ∀ (D0 : D8.SlotD x.V (n + 1)), D + 1 ≤ (D8.T0D D0).mn →
        SC.Phi.K4.k4case2 Lblk bblk Bbuf ω g (D8.T0D D0) D0.J (fun _ => False) =
          if la Lblk (lamK ω g Bbuf) = 0 then .a else .c := by
      intro D0 hmn0
      unfold SC.Phi.K4.k4case2
      dsimp only
      by_cases hl0 : la Lblk (lamK ω g Bbuf) = 0
      · rw [if_pos hl0, if_pos hl0]
      · rw [if_neg hl0, if_neg hl0]
        have hnot_b : ¬ ((∃ k ≤ la Lblk (lamK ω g Bbuf) / Lblk, SC.Phi.K4.notRegAt Lblk bblk (D8.T0D D0) D0.J k) ∨
            (∃ j ≤ la Lblk (lamK ω g Bbuf), SC.Phi.K4.exitsAt (D8.T0D D0) D0.J j)) := by
          rintro (⟨k, hk, hnr⟩ | ⟨j, hj, hex⟩)
          · have hkl : k * Lblk ≤ la Lblk (lamK ω g Bbuf) :=
              (Nat.le_div_iff_mul_le (by omega : 0 < Lblk)).mp hk
            obtain ⟨s, hs, hsmn⟩ := sub_some_of_lt_mn (D8.T0D D0) (SC.Phi.K4.chainPath D0.J (k * Lblk))
              (by simp [SC.Phi.K4.chainPath]; omega)
            unfold SC.Phi.K4.notRegAt at hnr
            rw [hs] at hnr
            simp only [SC.Phi.K4.chainPath, List.length_map, List.length_range] at hsmn
            omega
          · obtain ⟨s, hs, hsmn⟩ := sub_some_of_lt_mn (D8.T0D D0) (SC.Phi.K4.chainPath D0.J j)
              (by simp [SC.Phi.K4.chainPath]; omega)
            unfold SC.Phi.K4.exitsAt at hex
            rw [hs] at hex
            rcases hex with hleaf | hnone
            · obtain rfl := Option.some.inj hleaf
              simp [PTree.mn_leaf, SC.Phi.K4.chainPath] at hsmn; omega
            · cases hnone
        rw [if_neg hnot_b, if_neg (by simp)]
    unfold D8.link SCShort.z4UOrig SC.Proj.k4U
    dsimp only
    rw [hσu_eq, hcase_eq D_r hmn_r, hcase_eq D_r1 hmn_r1,
      ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    by_cases hl0 : la Lblk (lamK ω g Bbuf) = 0
    · -- Case `.a` (`la = 0`): difference is `(tv_r [] - tv_{r+1} []) * (1 - bv σu)`
      rw [if_pos hl0]
      simp only [yT, parS, ↓reduceIte]
      have hsp_eq : sp σ₁ [] = sp σ₂ [] := by unfold sp; dsimp only [σ₁, σ₂]; rw [hσ_agree [] (by simp)]
      rw [hsp_eq, show (tv T₁ σ₁ [] * (1 - bv σu) - sp σ₂ []) - (tv T₂ σ₂ [] * (1 - bv σu) - sp σ₂ []) =
          (tv T₁ σ₁ [] - tv T₂ σ₂ []) * (1 - bv σu) by ring, abs_mul]
      have htv0 : |tv T₁ σ₁ [] - tv T₂ σ₂ []| ≤ Δ := by
        have hsum := sum_tv_diff_le_dtSum hd Q ε h p x ht w hw hgood i a hphys hwgt hr1 hDr
          (by omega : g + 1 ≤ D) hmn_r hmn_r1 {[]} (fun y hy => by simp at hy; subst hy; simp)
        simpa only [Finset.sum_singleton] using hsum
      have h1_le : (1 : ℝ) ≤ C_la hd ε * thetaR2 hd ε ^ g := by
        have hdp := dpow_la_le_thetaR2_pow hd ε h g
        dsimp only at hdp
        have h0 : la (D0.len (n + 1) (D0.small hd ε))
            (lamK (ConcreteCA1.L.omegaT (n + 1) (D0.early hd ε)) g (D0.buffer (n + 1) (D0.small hd ε))) = 0 := hl0
        rw [h0, Nat.cast_zero, mul_zero] at hdp
        simpa only [dpow, neg_zero, Real.rpow_zero] using hdp
      have hC_ge : C_la hd ε ≤ C_u6 hd ε h := by
        unfold C_u6; dsimp only
        have hpos : 0 ≤ 2 * (1 + 272 * 3 * ((n + 1 : ℕ) : ℝ)) +
            3 * (64 * ((n + 1 : ℕ) : ℝ) * (D0.len (n + 1) (D0.small hd ε) : ℝ)) := by positivity
        nlinarith only [hpos, C_la_pos hd ε]
      have hth_ge : (1 : ℝ) ≤ C_u6 hd ε h * thetaR2 hd ε ^ g :=
        h1_le.trans (mul_le_mul_of_nonneg_right hC_ge (pow_nonneg (thetaR2_pos hd ε).le _))
      calc |tv T₁ σ₁ [] - tv T₂ σ₂ []| * |1 - bv σu|
          ≤ Δ * 1 := mul_le_mul htv0 (abs_one_sub_bv σu) (abs_nonneg _) hΔ0
        _ = 1 * Δ := by ring
        _ ≤ (C_u6 hd ε h * thetaR2 hd ε ^ g) * Δ := mul_le_mul_of_nonneg_right hth_ge hΔ0
    · -- Case `.c` (`la = m0 * Lblk > 0`)
      rw [if_neg hl0]
      dsimp only
      let l := la Lblk (lamK ω g Bbuf)
      let a_pos : Pos n := SC.Phi.K4.chainPath D_r.J l
      have ha_agree : k4a Lblk Bbuf ω g D_r1.J = a_pos :=
        (slot_chainPath_agree x w i a hphys (by omega : l ≤ r)).symm
      have ha_r_eq : k4a Lblk Bbuf ω g D_r.J = a_pos := rfl
      rw [ha_r_eq, ha_agree]
      have hyT_eq : yT (pN n) σu σ₂ a_pos = yT (pN n) σu σ₁ a_pos := by
        unfold yT sp parS
        have h1 : σ₂ a_pos = σ₁ a_pos := (hσ_agree a_pos (by simp [a_pos, SC.Phi.K4.chainPath]; omega)).symm
        rw [h1]
        split_ifs with ha0
        · rfl
        · dsimp only [σ₁, σ₂]
          rw [hσ_agree a_pos.dropLast (by rw [List.length_dropLast]; simp [a_pos, SC.Phi.K4.chainPath]; omega)]
      change |((tv T₁ σ₁ [] - tvO T₁ σ₁ a_pos (pN n) []) * (1 - bv σu) +
            k3Q Lblk T₁ (isRegOf Lblk bblk (D8.T0D D_r) (fun _ => false)) (some (a_pos, pN n)) σu σ₁ a_pos *
              yT (pN n) σu σ₁ a_pos) -
          ((tv T₂ σ₂ [] - tvO T₂ σ₂ a_pos (pN n) []) * (1 - bv σu) +
            k3Q Lblk T₂ (isRegOf Lblk bblk (D8.T0D D_r1) (fun _ => false)) (some (a_pos, pN n)) σu σ₂ a_pos *
              yT (pN n) σu σ₂ a_pos)| ≤ _
      rw [hyT_eq]
      -- Split into `divdiff_diff` term + `k3Q_diff` term
      have hsplit : ((tv T₁ σ₁ [] - tvO T₁ σ₁ a_pos (pN n) []) * (1 - bv σu) +
            k3Q Lblk T₁ (isRegOf Lblk bblk (D8.T0D D_r) (fun _ => false)) (some (a_pos, pN n)) σu σ₁ a_pos *
              yT (pN n) σu σ₁ a_pos) -
          ((tv T₂ σ₂ [] - tvO T₂ σ₂ a_pos (pN n) []) * (1 - bv σu) +
            k3Q Lblk T₂ (isRegOf Lblk bblk (D8.T0D D_r1) (fun _ => false)) (some (a_pos, pN n)) σu σ₂ a_pos *
              yT (pN n) σu σ₁ a_pos) =
          ((tv T₁ σ₁ [] - tvO T₁ σ₁ a_pos (pN n) []) - (tv T₂ σ₂ [] - tvO T₂ σ₂ a_pos (pN n) [])) * (1 - bv σu) +
          (k3Q Lblk T₁ (isRegOf Lblk bblk (D8.T0D D_r) (fun _ => false)) (some (a_pos, pN n)) σu σ₁ a_pos -
            k3Q Lblk T₂ (isRegOf Lblk bblk (D8.T0D D_r1) (fun _ => false)) (some (a_pos, pN n)) σu σ₂ a_pos) *
              yT (pN n) σu σ₁ a_pos := by ring
      rw [hsplit]
      -- Bound Term 1 (`divdiff_diff_le` + `sum_tv_diff_le_dtSum`)
      have hdd := divdiff_diff_le hd ε h T₁ T₂ σ₁ σ₂ D_r.J l
        (by rw [hbblk_eq]; omega) (by rw [hbblk_eq]; omega)
      dsimp only at hdd
      have hdd_sum : |tv T₁ σ₁ a_pos - tv T₂ σ₂ a_pos| +
          ∑ k ∈ range l,
            (|tv T₁ σ₁ (SC.Phi.K4.chainPath D_r.J (k + 1)) - tv T₂ σ₂ (SC.Phi.K4.chainPath D_r.J (k + 1))| +
              ∑ j ∈ univ.erase (D_r.J k),
                |tv T₁ σ₁ (SC.Phi.K4.chainPath D_r.J k ++ [j]) - tv T₂ σ₂ (SC.Phi.K4.chainPath D_r.J k ++ [j])|) ≤
          2 * Δ := by
        let U1 : Finset (Pos n) := (range l).image fun k => SC.Phi.K4.chainPath D_r.J (k + 1)
        let U2 : Finset (Pos n) := (range l).biUnion fun k =>
          (univ.erase (D_r.J k)).image fun j => SC.Phi.K4.chainPath D_r.J k ++ [j]
        have hU1 : ∑ k ∈ range l, |tv T₁ σ₁ (SC.Phi.K4.chainPath D_r.J (k + 1)) -
            tv T₂ σ₂ (SC.Phi.K4.chainPath D_r.J (k + 1))| ≤ Δ := by
          have hinj : Set.InjOn (fun k => SC.Phi.K4.chainPath D_r.J (k + 1)) (range l : Set ℕ) := by
            intro k₁ _ k₂ _ he
            have := congrArg List.length he; simp [SC.Phi.K4.chainPath] at this; omega
          rw [← Finset.sum_image (f := fun y => |tv T₁ σ₁ y - tv T₂ σ₂ y|) fun _ h₁ _ h₂ he => hinj h₁ h₂ he]
          exact sum_tv_diff_le_dtSum hd Q ε h p x ht w hw hgood i a hphys hwgt hr1 hDr
            (by omega : g + 1 ≤ D) hmn_r hmn_r1 U1 fun y hy => by
              obtain ⟨k, hk, rfl⟩ := mem_image.mp hy
              simp [SC.Phi.K4.chainPath]; have := mem_range.mp hk; omega
        have hU2 : ∑ k ∈ range l, ∑ j ∈ univ.erase (D_r.J k),
            |tv T₁ σ₁ (SC.Phi.K4.chainPath D_r.J k ++ [j]) - tv T₂ σ₂ (SC.Phi.K4.chainPath D_r.J k ++ [j])| ≤ Δ := by
          have hdisj : Set.PairwiseDisjoint (range l : Set ℕ) (fun k =>
              (univ.erase (D_r.J k)).image fun j => SC.Phi.K4.chainPath D_r.J k ++ [j]) := by
            intro k₁ _ k₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro y hy1 hy2
            obtain ⟨_, _, rfl⟩ := mem_image.mp hy1
            obtain ⟨_, _, he⟩ := mem_image.mp hy2
            have := congrArg List.length he; simp [SC.Phi.K4.chainPath] at this; exact hne this.symm
          have hsum_eq : ∑ k ∈ range l, ∑ j ∈ univ.erase (D_r.J k),
                |tv T₁ σ₁ (SC.Phi.K4.chainPath D_r.J k ++ [j]) - tv T₂ σ₂ (SC.Phi.K4.chainPath D_r.J k ++ [j])| =
              ∑ y ∈ U2, |tv T₁ σ₁ y - tv T₂ σ₂ y| := by
            refine Eq.symm ((Finset.sum_biUnion hdisj).trans (sum_congr rfl fun k _ => ?_))
            exact Finset.sum_image (f := fun y => |tv T₁ σ₁ y - tv T₂ σ₂ y|) fun j₁ _ j₂ _ he =>
              (List.cons.inj (List.append_cancel_left he)).1
          rw [hsum_eq]
          exact sum_tv_diff_le_dtSum hd Q ε h p x ht w hw hgood i a hphys hwgt hr1 hDr
            (by omega : g + 1 ≤ D) hmn_r hmn_r1 U2 fun y hy => by
              obtain ⟨k, hk, hy'⟩ := mem_biUnion.mp hy
              obtain ⟨_, _, rfl⟩ := mem_image.mp hy'
              simp [SC.Phi.K4.chainPath]; have := mem_range.mp hk; omega
        have ha_le : |tv T₁ σ₁ a_pos - tv T₂ σ₂ a_pos| ≤
            ∑ k ∈ range l, |tv T₁ σ₁ (SC.Phi.K4.chainPath D_r.J (k + 1)) -
              tv T₂ σ₂ (SC.Phi.K4.chainPath D_r.J (k + 1))| := by
          have hl1 : 0 < l := Nat.pos_of_ne_zero hl0
          have hmem : l - 1 ∈ range l := mem_range.mpr (by omega)
          have heq : SC.Phi.K4.chainPath D_r.J (l - 1 + 1) = a_pos := by rw [Nat.sub_add_cancel hl1]
          rw [← heq]
          exact single_le_sum (f := fun k => |tv T₁ σ₁ (SC.Phi.K4.chainPath D_r.J (k + 1)) -
            tv T₂ σ₂ (SC.Phi.K4.chainPath D_r.J (k + 1))|) (fun _ _ => abs_nonneg _) hmem
        -- Wait: `|tv a| + ∑_{k<l} (|tv (k+1)| + ∑_{j≠J k} |tv|) ≤ 2 * U1 + U2`! Even tighter:
        -- `a` is ALREADY the `k = l - 1` term, or `U1 ∪ U2` is disjoint! Since `U1` and `U2` are DISJOINT
        -- (`U1` has `a_pos.take (k+1)` while `U2` differs from `a_pos` at index `k`), `U1 + U2 ≤ Δ`!
        have hU12_disj : Disjoint U1 U2 := by
          rw [Finset.disjoint_left]
          intro y hy1 hy2
          obtain ⟨k1, hk1, rfl⟩ := mem_image.mp hy1
          obtain ⟨k2, hk2, hy2'⟩ := mem_biUnion.mp hy2
          obtain ⟨j, hj, he⟩ := mem_image.mp hy2'
          have hlen := congrArg List.length he
          simp [SC.Phi.K4.chainPath] at hlen
          subst hlen
          rw [chainPath_succ_eq] at he
          exact (ne_of_mem_erase hj) (List.cons.inj (List.append_cancel_left he)).1
        have hU12 : ∑ k ∈ range l,
            (|tv T₁ σ₁ (SC.Phi.K4.chainPath D_r.J (k + 1)) - tv T₂ σ₂ (SC.Phi.K4.chainPath D_r.J (k + 1))| +
              ∑ j ∈ univ.erase (D_r.J k),
                |tv T₁ σ₁ (SC.Phi.K4.chainPath D_r.J k ++ [j]) - tv T₂ σ₂ (SC.Phi.K4.chainPath D_r.J k ++ [j])|) ≤ Δ := by
          rw [Finset.sum_add_distrib]
          have hinj1 : Set.InjOn (fun k => SC.Phi.K4.chainPath D_r.J (k + 1)) (range l : Set ℕ) := by
            intro k₁ _ k₂ _ he
            have := congrArg List.length he; simp [SC.Phi.K4.chainPath] at this; omega
          have hdisj2 : Set.PairwiseDisjoint (range l : Set ℕ) (fun k =>
              (univ.erase (D_r.J k)).image fun j => SC.Phi.K4.chainPath D_r.J k ++ [j]) := by
            intro k₁ _ k₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro y hy1 hy2
            obtain ⟨_, _, rfl⟩ := mem_image.mp hy1
            obtain ⟨_, _, he⟩ := mem_image.mp hy2
            have := congrArg List.length he; simp [SC.Phi.K4.chainPath] at this; exact hne this.symm
          have h1e : ∑ k ∈ range l, |tv T₁ σ₁ (SC.Phi.K4.chainPath D_r.J (k + 1)) -
              tv T₂ σ₂ (SC.Phi.K4.chainPath D_r.J (k + 1))| = ∑ y ∈ U1, |tv T₁ σ₁ y - tv T₂ σ₂ y| :=
            (Finset.sum_image (f := fun y => |tv T₁ σ₁ y - tv T₂ σ₂ y|) fun _ h₁ _ h₂ he => hinj1 h₁ h₂ he).symm
          have h2e : ∑ k ∈ range l, ∑ j ∈ univ.erase (D_r.J k),
                |tv T₁ σ₁ (SC.Phi.K4.chainPath D_r.J k ++ [j]) - tv T₂ σ₂ (SC.Phi.K4.chainPath D_r.J k ++ [j])| =
              ∑ y ∈ U2, |tv T₁ σ₁ y - tv T₂ σ₂ y| := by
            refine Eq.symm ((Finset.sum_biUnion hdisj2).trans (sum_congr rfl fun k _ => ?_))
            exact Finset.sum_image (f := fun y => |tv T₁ σ₁ y - tv T₂ σ₂ y|) fun j₁ _ j₂ _ he =>
              (List.cons.inj (List.append_cancel_left he)).1
          rw [h1e, h2e, ← Finset.sum_union hU12_disj]
          exact sum_tv_diff_le_dtSum hd Q ε h p x ht w hw hgood i a hphys hwgt hr1 hDr
            (by omega : g + 1 ≤ D) hmn_r hmn_r1 (U1 ∪ U2) fun y hy => by
              rcases mem_union.mp hy with h1 | h2
              · obtain ⟨k, hk, rfl⟩ := mem_image.mp h1; simp [SC.Phi.K4.chainPath]; have := mem_range.mp hk; omega
              · obtain ⟨k, hk, h2'⟩ := mem_biUnion.mp h2; obtain ⟨_, _, rfl⟩ := mem_image.mp h2'
                simp [SC.Phi.K4.chainPath]; have := mem_range.mp hk; omega
        linarith only [ha_le, hU1, hU12]
      -- Bound Term 2 (`k3Q_diff_le` + `sum_tv_diff_le_dtSum` + `sum_tvO_diff_chain_le`)
      let m0 := ⌊(lamK ω g Bbuf - 1) / (Lblk : ℝ)⌋₊
      have hl_eq : l = m0 * Lblk := by simp [l, la, m0, mul_comm]
      have hal : a_pos.length = m0 * Lblk := by
        simp [a_pos, SC.Phi.K4.chainPath, hl_eq]
      have hreg₁ : ∀ k < m0, isRegOf Lblk bblk (D8.T0D D_r) (fun _ => false) (a_pos.take (k * Lblk)) = true := fun k hk => by
        have hlen : (a_pos.take (k * Lblk)).length = k * Lblk := by
          rw [List.length_take, hal, min_eq_left (Nat.mul_le_mul_right Lblk hk.le)]
        refine isRegOf_false_of_le_mn hL1 (D8.T0D D_r) _ (by rw [hlen]; exact dvd_mul_left Lblk k) ?_
        rw [hlen]; have : k * Lblk ≤ l := by rw [hl_eq]; exact Nat.mul_le_mul_right Lblk hk.le
        omega
      have hreg₂ : ∀ k < m0, isRegOf Lblk bblk (D8.T0D D_r1) (fun _ => false) (a_pos.take (k * Lblk)) = true := fun k hk => by
        have hlen : (a_pos.take (k * Lblk)).length = k * Lblk := by
          rw [List.length_take, hal, min_eq_left (Nat.mul_le_mul_right Lblk hk.le)]
        refine isRegOf_false_of_le_mn hL1 (D8.T0D D_r1) _ (by rw [hlen]; exact dvd_mul_left Lblk k) ?_
        rw [hlen]; have : k * Lblk ≤ l := by rw [hl_eq]; exact Nat.mul_le_mul_right Lblk hk.le
        omega
      have hnb_Q : ∀ k < m0, ∀ s' : Pos n, s'.length = Lblk →
          NotBelowOv (some (a_pos, pN n)) (a_pos.take (k * Lblk) ++ s') := by
        intro k hk s' hs' a' _ he ⟨hpre, hne⟩
        obtain rfl := (Prod.mk.inj (Option.some.inj he)).1
        have hle := hpre.length_le
        have hkl : (a_pos.take (k * Lblk)).length = k * Lblk := by
          rw [List.length_take, hal, min_eq_left (Nat.mul_le_mul_right Lblk hk.le)]
        have hlen : (a_pos.take (k * Lblk) ++ s').length = (k + 1) * Lblk := by
          simp [hkl, hs']; ring
        rw [hlen, hal] at hle
        have hkm : (k + 1) * Lblk ≤ m0 * Lblk := Nat.mul_le_mul_right Lblk hk
        have heq_len : a_pos.length = (a_pos.take (k * Lblk) ++ s').length := by rw [hlen, hal]; omega
        exact hne (List.IsPrefix.eq_of_length hpre heq_len)
      have hkQ := k3Q_diff_le hd ε h T₁ T₂
        (isRegOf Lblk bblk (D8.T0D D_r) (fun _ => false))
        (isRegOf Lblk bblk (D8.T0D D_r1) (fun _ => false))
        (some (a_pos, pN n)) (fun _ _ he => (Prod.mk.inj (Option.some.inj he)).2.symm)
        σu σ₁ σ₂ a_pos m0 hal hreg₁ hreg₂
        (by rw [hbblk_eq]; simp [a_pos, SC.Phi.K4.chainPath]; omega)
        (by rw [hbblk_eq]; simp [a_pos, SC.Phi.K4.chainPath]; omega) hnb_Q
        (fun p hp => hσ_agree p (by simp [a_pos, SC.Phi.K4.chainPath] at hp; omega))
      dsimp only at hkQ
      -- Bound the shell-site sum in `hkQ` by `3 * Δ` (`Δ` for non-chain shells + `2 * Δ` for chain shells!)
      have hkQ_sum : ∑ k ∈ range m0, ∑ s' ∈ leaves (PTree.full Lblk : PTree n),
          |tf T₁ σ₁ (some (a_pos, pN n)) (a_pos.take (k * Lblk) ++ s') -
            tf T₂ σ₂ (some (a_pos, pN n)) (a_pos.take (k * Lblk) ++ s')| ≤ 3 * Δ := by
        let sChain : ℕ → Pos n := fun k => (a_pos.take ((k + 1) * Lblk)).drop (k * Lblk)
        have hsChain_mem : ∀ k < m0, sChain k ∈ leaves (PTree.full Lblk : PTree n) := fun k hk => by
          rw [SC.Proj.mem_leaves_full]
          have h1 : (k + 1) * Lblk ≤ a_pos.length := by rw [hal]; exact Nat.mul_le_mul_right Lblk hk
          rw [List.length_drop, List.length_take, min_eq_left h1, add_mul, one_mul, Nat.add_sub_cancel_left]
        have hchain_app : ∀ k < m0, a_pos.take (k * Lblk) ++ sChain k = SC.Phi.K4.chainPath D_r.J ((k + 1) * Lblk) := by
          intro k hk
          have h1 : k * Lblk ≤ (k + 1) * Lblk := Nat.mul_le_mul_right Lblk (Nat.le_succ k)
          have h2 : a_pos.take (k * Lblk) = (a_pos.take ((k + 1) * Lblk)).take (k * Lblk) := by
            rw [List.take_take, min_eq_left h1]
          rw [h2, List.take_append_drop]
          exact chainPath_take_eq (by rw [hl_eq]; exact Nat.mul_le_mul_right Lblk hk)
        have hnot_pre : ∀ k < m0, ∀ s' ∈ (leaves (PTree.full Lblk : PTree n)).erase (sChain k),
            ¬ (a_pos.take (k * Lblk) ++ s') <+: a_pos := by
          intro k hk s' hs' hpre
          have hlen_s' := (SC.Proj.mem_leaves_full Lblk s').mp (mem_of_mem_erase hs')
          have hkl : (a_pos.take (k * Lblk)).length = k * Lblk := by
            rw [List.length_take, hal, min_eq_left (Nat.mul_le_mul_right Lblk hk.le)]
          have hlen_app : (a_pos.take (k * Lblk) ++ s').length = (k + 1) * Lblk := by
            rw [List.length_append, hkl, hlen_s']; ring
          have htk := List.prefix_iff_eq_take.mp hpre
          rw [hlen_app] at htk
          have h2 : a_pos.take ((k + 1) * Lblk) = a_pos.take (k * Lblk) ++ sChain k := by
            have := hchain_app k hk
            rw [chainPath_take_eq (by rw [hl_eq]; exact Nat.mul_le_mul_right Lblk hk)]
            exact this.symm
          rw [h2] at htk
          exact (ne_of_mem_erase hs') (List.append_cancel_left htk)
        -- Split each `k` into `sChain k` (chain `tvO`) + `erase (sChain k)` (non-chain `tv`)
        have hsplit_k : ∀ k ∈ range m0,
            ∑ s' ∈ leaves (PTree.full Lblk : PTree n),
              |tf T₁ σ₁ (some (a_pos, pN n)) (a_pos.take (k * Lblk) ++ s') -
                tf T₂ σ₂ (some (a_pos, pN n)) (a_pos.take (k * Lblk) ++ s')| =
            |tvO T₁ σ₁ a_pos (pN n) (SC.Phi.K4.chainPath D_r.J ((k + 1) * Lblk)) -
              tvO T₂ σ₂ a_pos (pN n) (SC.Phi.K4.chainPath D_r.J ((k + 1) * Lblk))| +
            ∑ s' ∈ (leaves (PTree.full Lblk : PTree n)).erase (sChain k),
              |tv T₁ σ₁ (a_pos.take (k * Lblk) ++ s') - tv T₂ σ₂ (a_pos.take (k * Lblk) ++ s')| := by
          intro k hk
          have hkm := mem_range.mp hk
          rw [← Finset.add_sum_erase _ _ (hsChain_mem k hkm)]
          congr 1
          · rw [hchain_app k hkm]; rfl
          · refine sum_congr rfl fun s' hs' => ?_
            have hnp := hnot_pre k hkm s' hs'
            have hnp2 : ¬ a_pos <+: (a_pos.take (k * Lblk) ++ s') := fun ha => by
              have hls := (SC.Proj.mem_leaves_full Lblk s').mp (mem_of_mem_erase hs')
              have hkl : (a_pos.take (k * Lblk)).length = k * Lblk := by
                rw [List.length_take, hal, min_eq_left (Nat.mul_le_mul_right Lblk hkm.le)]
              have hlen_app : (a_pos.take (k * Lblk) ++ s').length = (k + 1) * Lblk := by
                rw [List.length_append, hkl, hls]; ring
              have hlen_le : (k + 1) * Lblk ≤ a_pos.length := by rw [hal]; exact Nat.mul_le_mul_right Lblk hkm
              have h1 := List.prefix_iff_eq_take.mp ha
              rw [List.take_of_length_le (by have := ha.length_le; omega)] at h1
              exact hnp (h1 ▸ List.prefix_refl _)
            change |tvO T₁ σ₁ a_pos (pN n) _ - tvO T₂ σ₂ a_pos (pN n) _| = _
            rw [tvO_eq_tv_of_not_prefix T₁ σ₁ a_pos (pN n) _ hnp hnp2,
              tvO_eq_tv_of_not_prefix T₂ σ₂ a_pos (pN n) _ hnp hnp2]
        rw [sum_congr rfl hsplit_k, Finset.sum_add_distrib]
        -- Chain part `≤ 2 * Δ` via `sum_tvO_diff_chain_le`
        have hpart1 : ∑ k ∈ range m0,
            |tvO T₁ σ₁ a_pos (pN n) (SC.Phi.K4.chainPath D_r.J ((k + 1) * Lblk)) -
              tvO T₂ σ₂ a_pos (pN n) (SC.Phi.K4.chainPath D_r.J ((k + 1) * Lblk))| ≤ 2 * Δ := by
          have hinj : Set.InjOn (fun k => (k + 1) * Lblk) (range m0 : Set ℕ) := fun k₁ _ k₂ _ he => by
            have := Nat.eq_of_mul_eq_mul_right (by omega : 0 < Lblk) he; omega
          have hsub : (range m0).image (fun k => (k + 1) * Lblk) ⊆ range (l + 1) := fun t ht => by
            obtain ⟨k, hk, rfl⟩ := mem_image.mp ht
            have h1 : (k + 1) * Lblk ≤ l := by
              rw [show l = m0 * Lblk by simp [l, la, m0, mul_comm]]
              exact Nat.mul_le_mul_right Lblk (mem_range.mp hk)
            exact mem_range.mpr (by omega)
          have hle1 : ∑ k ∈ range m0,
              |tvO T₁ σ₁ a_pos (pN n) (SC.Phi.K4.chainPath D_r.J ((k + 1) * Lblk)) -
                tvO T₂ σ₂ a_pos (pN n) (SC.Phi.K4.chainPath D_r.J ((k + 1) * Lblk))| ≤
              ∑ t ∈ range (l + 1),
                |tvO T₁ σ₁ a_pos (pN n) (SC.Phi.K4.chainPath D_r.J t) -
                  tvO T₂ σ₂ a_pos (pN n) (SC.Phi.K4.chainPath D_r.J t)| := by
            rw [← Finset.sum_image (f := fun t => |tvO T₁ σ₁ a_pos (pN n) (SC.Phi.K4.chainPath D_r.J t) -
                tvO T₂ σ₂ a_pos (pN n) (SC.Phi.K4.chainPath D_r.J t)|) fun _ h₁ _ h₂ he => hinj h₁ h₂ he]
            exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => abs_nonneg _
          have hle2 := sum_tvO_diff_chain_le hd ε h T₁ T₂ σ₁ σ₂ D_r.J l
            (by rw [hbblk_eq]; omega) (by rw [hbblk_eq]; omega)
          dsimp only at hle2
          -- Side nodes `chainPath J j ++ [i]` (`j < l, i ≠ J j`) are pairwise distinct and `≤ l ≤ g`
          let Us : Finset (Pos n) := (range l).biUnion fun j =>
            (univ.erase (D_r.J j)).image fun i' => SC.Phi.K4.chainPath D_r.J j ++ [i']
          have hdisj : Set.PairwiseDisjoint (range l : Set ℕ) (fun j =>
              (univ.erase (D_r.J j)).image fun i' => SC.Phi.K4.chainPath D_r.J j ++ [i']) := by
            intro j₁ _ j₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro y hy1 hy2
            obtain ⟨_, _, rfl⟩ := mem_image.mp hy1
            obtain ⟨_, _, he⟩ := mem_image.mp hy2
            have := congrArg List.length he; simp [SC.Phi.K4.chainPath] at this; exact hne this.symm
          have hUs : ∑ j ∈ range l, ∑ i' ∈ univ.erase (D_r.J j),
                |tv T₁ σ₁ (SC.Phi.K4.chainPath D_r.J j ++ [i']) - tv T₂ σ₂ (SC.Phi.K4.chainPath D_r.J j ++ [i'])| ≤ Δ := by
            have heq : ∑ j ∈ range l, ∑ i' ∈ univ.erase (D_r.J j),
                  |tv T₁ σ₁ (SC.Phi.K4.chainPath D_r.J j ++ [i']) - tv T₂ σ₂ (SC.Phi.K4.chainPath D_r.J j ++ [i'])| =
                ∑ y ∈ Us, |tv T₁ σ₁ y - tv T₂ σ₂ y| := by
              refine Eq.symm ((Finset.sum_biUnion hdisj).trans (sum_congr rfl fun j _ => ?_))
              exact Finset.sum_image (f := fun y => |tv T₁ σ₁ y - tv T₂ σ₂ y|) fun i₁ _ i₂ _ he =>
                (List.cons.inj (List.append_cancel_left he)).1
            rw [heq]
            exact sum_tv_diff_le_dtSum hd Q ε h p x ht w hw hgood i a hphys hwgt hr1 hDr
              (by omega : g + 1 ≤ D) hmn_r hmn_r1 Us fun y hy => by
                obtain ⟨j, hj, hy'⟩ := mem_biUnion.mp hy
                obtain ⟨_, _, rfl⟩ := mem_image.mp hy'
                simp [SC.Phi.K4.chainPath]; have := mem_range.mp hj; omega
          exact (hle1.trans hle2).trans (mul_le_mul_of_nonneg_left hUs (by norm_num))
        -- Non-chain shell part `≤ Δ` (pairwise distinct lengths `(k + 1) * Lblk`!)
        have hpart2 : ∑ k ∈ range m0, ∑ s' ∈ (leaves (PTree.full Lblk : PTree n)).erase (sChain k),
            |tv T₁ σ₁ (a_pos.take (k * Lblk) ++ s') - tv T₂ σ₂ (a_pos.take (k * Lblk) ++ s')| ≤ Δ := by
          let Uq : Finset (Pos n) := (range m0).biUnion fun k =>
            ((leaves (PTree.full Lblk : PTree n)).erase (sChain k)).image fun s' => a_pos.take (k * Lblk) ++ s'
          have hdisj : Set.PairwiseDisjoint (range m0 : Set ℕ) (fun k =>
              ((leaves (PTree.full Lblk : PTree n)).erase (sChain k)).image fun s' => a_pos.take (k * Lblk) ++ s') := by
            intro k₁ hk₁ k₂ hk₂ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro y hy1 hy2
            obtain ⟨s₁, hs₁, rfl⟩ := mem_image.mp hy1
            obtain ⟨s₂, hs₂, he⟩ := mem_image.mp hy2
            have hl1 := (SC.Proj.mem_leaves_full Lblk s₁).mp (mem_of_mem_erase hs₁)
            have hl2 := (SC.Proj.mem_leaves_full Lblk s₂).mp (mem_of_mem_erase hs₂)
            have h1 : k₁ * Lblk ≤ a_pos.length := by rw [hal]; exact Nat.mul_le_mul_right Lblk (mem_range.mp hk₁).le
            have h2 : k₂ * Lblk ≤ a_pos.length := by rw [hal]; exact Nat.mul_le_mul_right Lblk (mem_range.mp hk₂).le
            have hlen := congrArg List.length he
            simp only [List.length_append, List.length_take, min_eq_left h1, min_eq_left h2, hl1, hl2] at hlen
            exact hne (Nat.eq_of_mul_eq_mul_right (by omega : 0 < Lblk) (by omega)).symm
          have heq : ∑ k ∈ range m0, ∑ s' ∈ (leaves (PTree.full Lblk : PTree n)).erase (sChain k),
                |tv T₁ σ₁ (a_pos.take (k * Lblk) ++ s') - tv T₂ σ₂ (a_pos.take (k * Lblk) ++ s')| =
              ∑ y ∈ Uq, |tv T₁ σ₁ y - tv T₂ σ₂ y| := by
            refine Eq.symm ((Finset.sum_biUnion hdisj).trans (sum_congr rfl fun k _ => ?_))
            exact Finset.sum_image (f := fun y => |tv T₁ σ₁ y - tv T₂ σ₂ y|) fun _ _ _ _ he =>
              List.append_cancel_left he
          rw [heq]
          exact sum_tv_diff_le_dtSum hd Q ε h p x ht w hw hgood i a hphys hwgt hr1 hDr
            (by omega : g + 1 ≤ D) hmn_r hmn_r1 Uq fun y hy => by
              obtain ⟨k, hk, hy'⟩ := mem_biUnion.mp hy
              obtain ⟨s', hs', rfl⟩ := mem_image.mp hy'
              have hls := (SC.Proj.mem_leaves_full Lblk s').mp (mem_of_mem_erase hs')
              have h1 : k * Lblk ≤ a_pos.length := by rw [hal]; exact Nat.mul_le_mul_right Lblk (mem_range.mp hk).le
              have h2 : (k + 1) * Lblk ≤ l := by
                rw [hl_eq]
                exact Nat.mul_le_mul_right Lblk (mem_range.mp hk)
              have hkl_add : k * Lblk + Lblk = (k + 1) * Lblk := by ring
              simp only [List.length_append, List.length_take, min_eq_left h1, hls]
              omega
        linarith only [hpart1, hpart2]
      -- Combine Term 1 and Term 2 and convert `dpow ((1 - epsZ8/2) * l)` to `C_la * thetaR2 ^ g`
      have hdp := dpow_la_le_thetaR2_pow hd ε h g
      dsimp only at hdp
      have hdp0 : 0 ≤ dpow n ((1 - epsZ8 hd ε / 2) * (l : ℝ)) := dpow_nonneg _ _
      have ha_len : a_pos.length = l := by simp [a_pos, SC.Phi.K4.chainPath]
      rw [ha_len] at hkQ
      have hT1 : |((tv T₁ σ₁ [] - tvO T₁ σ₁ a_pos (pN n) []) -
            (tv T₂ σ₂ [] - tvO T₂ σ₂ a_pos (pN n) [])) * (1 - bv σu)| ≤
          2 * (1 + 272 * 3 * ((n + 1 : ℕ) : ℝ)) * dpow n ((1 - epsZ8 hd ε / 2) * (l : ℝ)) * Δ := by
        rw [abs_mul]
        calc _ ≤ ((1 + 272 * 3 * ((n + 1 : ℕ) : ℝ)) * dpow n ((1 - epsZ8 hd ε / 2) * (l : ℝ)) * (2 * Δ)) * 1 :=
              mul_le_mul (hdd.trans (mul_le_mul_of_nonneg_left hdd_sum (mul_nonneg (by positivity) hdp0)))
                (abs_one_sub_bv σu) (abs_nonneg _)
                (mul_nonneg (mul_nonneg (by positivity) hdp0) (mul_nonneg (by norm_num) hΔ0))
          _ = _ := by ring
      have hT2 : |(k3Q Lblk T₁ (isRegOf Lblk bblk (D8.T0D D_r) (fun _ => false)) (some (a_pos, pN n)) σu σ₁ a_pos -
            k3Q Lblk T₂ (isRegOf Lblk bblk (D8.T0D D_r1) (fun _ => false)) (some (a_pos, pN n)) σu σ₂ a_pos) *
              yT (pN n) σu σ₁ a_pos| ≤
          3 * (64 * ((n + 1 : ℕ) : ℝ) * (Lblk : ℝ)) * dpow n ((1 - epsZ8 hd ε / 2) * (l : ℝ)) * Δ := by
        rw [abs_mul]
        calc _ ≤ (64 * ((n + 1 : ℕ) : ℝ) * (Lblk : ℝ) * dpow n ((1 - epsZ8 hd ε / 2) * (l : ℝ)) * (3 * Δ)) * 1 :=
              mul_le_mul (hkQ.trans (mul_le_mul_of_nonneg_left hkQ_sum (mul_nonneg (by positivity) hdp0)))
                (abs_yT_pN hd σu σ₁ a_pos) (abs_nonneg _)
                (mul_nonneg (mul_nonneg (by positivity) hdp0) (mul_nonneg (by norm_num) hΔ0))
          _ = _ := by ring
      have hsum12 := (abs_add_le _ _).trans (add_le_add hT1 hT2)
      have hcoef_le : 2 * (1 + 272 * 3 * ((n + 1 : ℕ) : ℝ)) + 3 * (64 * ((n + 1 : ℕ) : ℝ) * (Lblk : ℝ)) ≤
          1 + (2 * (1 + 272 * 3 * ((n + 1 : ℕ) : ℝ)) + 3 * (64 * ((n + 1 : ℕ) : ℝ) * (Lblk : ℝ))) := by linarith only
      calc _ ≤ (2 * (1 + 272 * 3 * ((n + 1 : ℕ) : ℝ)) + 3 * (64 * ((n + 1 : ℕ) : ℝ) * (Lblk : ℝ))) *
              dpow n ((1 - epsZ8 hd ε / 2) * (l : ℝ)) * Δ := by
            linarith only [hsum12]
        _ ≤ (1 + (2 * (1 + 272 * 3 * ((n + 1 : ℕ) : ℝ)) + 3 * (64 * ((n + 1 : ℕ) : ℝ) * (Lblk : ℝ)))) *
              (C_la hd ε * thetaR2 hd ε ^ g) * Δ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hcoef_le hdp hdp0 (by positivity)) hΔ0
        _ = C_u6 hd ε h * thetaR2 hd ε ^ g * Δ := by unfold C_u6; dsimp only; rw [hLblk_eq]; ring

/-- **Main `(U6)` Theorem** for arbitrary `d ≥ 2`: on `SampleGood`, for every physical non-`stat`
row `i` and truncation depth `r ≥ SCStops.Ng (plan hd Q ε h).M (D4.firstLevel (plan hd Q ε h)) g`,
`‖D8.link ... r - D8.link ... (r + 1)‖ ≤ C_u6 hd ε h * thetaR2 hd ε ^ g * Δ_obs(g)`. -/
theorem u6_diff_bound {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m)
    (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d) (ht : 1 ≤ x.t)
    (w : Word d x.t) (hw : (x.P.bareRun w).isSome)
    {η : D6.Sample (plan hd Q ε h) p x} (hgood : SampleGood hd Q ε h p x η)
    (i : D6.Index d x.t) (a : D6.Label d)
    (hphys : D6.physical x w i = some a) (hwgt : D6.weight x w i (some a) ≠ 1)
    (g r : ℕ) (hr : SCStops.Ng (plan hd Q ε h).M (D4.firstLevel (plan hd Q ε h)) g ≤ r) :
    let L₀ := plan hd Q ε h
    let K₀ := D6.Grid L₀ p x
    let draw := D6.observed x L₀ p η
    let D_r := D8.slot x w i r
    let D_r1 := D8.slot x w i (r + 1)
    let pmFn := D6.promote x w draw.status (some a)
    let pm : D8.Dart x → Bool := fun e => pmFn e.1 e.2
    let st_r := D8.marks x D_r (D8.terminals x K₀ D_r none) pm
    let st_r1 := D8.marks x D_r1 (D8.terminals x K₀ D_r1 none) pm
    let T := D6.cut x w i (some a)
    let rp := D6.actual x w L₀ draw.status
    ‖D8.link x K₀ D_r none st_r draw.spin g - D8.link x K₀ D_r1 none st_r1 draw.spin g‖ ≤
      C_u6 hd ε h * thetaR2 hd ε ^ g *
        ∑ wy ∈ T.S.filter (fun wy => wy.length ≤ g),
          |∑ k : Fin 3, SCLevels.rowS x.P.GS (bbOf x.P w) { rp.F with y := fun _ => wy } r (i, k)
            (ConcreteD.bv draw.redraw)| := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  exact u6_diff_bound_succ hd Q ε h p x ht w hw hgood i a hphys hwgt g r hr

end U6Main

end CritFPTAS.CA1V2J.P16.altAgy
end
