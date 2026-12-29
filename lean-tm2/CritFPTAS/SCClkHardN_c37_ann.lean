import CritFPTAS.SCClkHardSubDefs
import CritFPTAS.snclockFinal
import CritFPTAS.SCClkRowsRd

/-!
# CLOCKS-HARD sub-node `c37_ann` (proof; obligation `scclkhard`, round 1)

Proves `SCClkHard.C37AnnStmt d` (`SCClkHardSubDefs.lean:124`, `SCClkHardSubNodes.lean:35`,
`proof/clocks.md:509`), providing `N.c37_ann` (`PlanSig.c37_ann`) and `c37_ann_proof`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkHard
namespace N

open Finset SCScores

/-! ## Elementary analytic helpers -/

/-- `e^u ≤ 1 + u e^U` for `0 ≤ u ≤ U` (`Real.add_one_le_exp`). -/
theorem c37_ann_exp_le_one_add {u U : ℝ} (hu0 : 0 ≤ u) (huU : u ≤ U) :
    Real.exp u ≤ 1 + u * Real.exp U := by
  have h1 : -u + 1 ≤ Real.exp (-u) := Real.add_one_le_exp (-u)
  have h2 : (-u + 1) * Real.exp u ≤ Real.exp (-u) * Real.exp u :=
    mul_le_mul_of_nonneg_right h1 (Real.exp_pos u).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  have h3 : Real.exp u ≤ 1 + u * Real.exp u := by linarith
  have h4 : u * Real.exp u ≤ u * Real.exp U :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr huU) hu0
  linarith

/-- `((1 - t)^m)^(-c) ≤ exp(2 c m t)` for `0 ≤ t`, `2t ≤ 1`, `c ≥ 0` (`SCCLKHARD-design.md:771`). -/
theorem c37_ann_one_sub_pow_rpow_neg_le {t c : ℝ} (ht0 : 0 ≤ t) (ht1 : 2 * t ≤ 1)
    (hc : 0 ≤ c) (m : ℕ) :
    ((1 - t) ^ m) ^ (-c) ≤ Real.exp (2 * c * (m : ℝ) * t) := by
  have h1t : 0 < 1 - t := by linarith
  have hinv_le : (1 - t)⁻¹ ≤ 1 + 2 * t := by
    rw [inv_eq_one_div, div_le_iff₀ h1t]
    nlinarith
  have hinv_exp : (1 - t)⁻¹ ≤ Real.exp (2 * t) :=
    hinv_le.trans (by linarith [Real.add_one_le_exp (2 * t)])
  have hpow_le : (1 - t)⁻¹ ^ m ≤ Real.exp (2 * t) ^ m :=
    pow_le_pow_left₀ (inv_nonneg.mpr h1t.le) hinv_exp m
  have hrpow : ((1 - t) ^ m) ^ (-c) = ((1 - t)⁻¹ ^ m) ^ c := by
    rw [Real.rpow_neg (pow_nonneg h1t.le m), ← Real.inv_rpow (pow_nonneg h1t.le m), inv_pow]
  rw [hrpow]
  calc ((1 - t)⁻¹ ^ m) ^ c ≤ (Real.exp (2 * t) ^ m) ^ c :=
        Real.rpow_le_rpow (pow_nonneg (inv_nonneg.mpr h1t.le) m) hpow_le hc
    _ = (Real.exp ((m : ℝ) * (2 * t))) ^ c := by rw [← Real.exp_nat_mul]
    _ = Real.exp ((m : ℝ) * (2 * t) * c) := by rw [← Real.exp_mul]
    _ = Real.exp (2 * c * (m : ℝ) * t) := by congr 1; ring

/-! ## Posterior, `sDev`, and block-kernel bounds -/

/-- Intersecting an independent set with any set stays independent (`SCClock.lean:155`). -/
theorem c37_ann_indep_inter {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {S A : Finset V} (hA : A ∈ indepSets G S) (B' : Finset V) :
    A ∩ B' ∈ indepSets G S := by
  have hA' := SCClock.mem_indepSets.mp hA
  exact SCClock.mem_indepSets.mpr ⟨inter_subset_left.trans hA'.1,
    fun x hx z hz => hA'.2 x (mem_inter.mp hx).1 z (mem_inter.mp hz).1⟩

/-- Pattern probabilities under a valid posterior lie in `[0, 1]` (`SCClock.lean:245`). -/
theorem c37_ann_postE_patInd_mem_Icc {V : Type*} [DecidableEq V] {M : SCClock.ClockData V}
    (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ) (B' ρ : Finset V) :
    0 ≤ M.postE A k (patInd B' ρ) ∧ M.postE A k (patInd B' ρ) ≤ 1 := by
  have h1 := SCClock.ClockData.sum_postLaw hM hA k
  unfold SCClock.ClockData.postE
  constructor
  · exact sum_nonneg fun I _ =>
      mul_nonneg (SCClock.ClockData.postLaw_nonneg hM A k I) (by unfold patInd; split_ifs <;> norm_num)
  · calc ∑ I ∈ indepSets M.G M.S, M.postLaw A k I * patInd B' ρ I
        ≤ ∑ I ∈ indepSets M.G M.S, M.postLaw A k I := sum_le_sum fun I _ => by
          have := SCClock.ClockData.postLaw_nonneg hM A k I
          unfold patInd; split_ifs <;> nlinarith
      _ = 1 := h1

/-- `|devP| ≤ 1` for any independent announced set (`SCClkHardDefs.lean:162`). -/
theorem c37_ann_devP_abs_le_one {V : Type*} [DecidableEq V] {ι : Type*}
    {M : SCClock.ClockData V} (hM : M.Valid) (Bs : ι → Finset V) {A : Finset V}
    (hA : A ∈ indepSets M.G M.S) (k : ℕ) (i : ι) (ρ : Finset V) :
    |devP M Bs A k i ρ| ≤ 1 := by
  have hm := c37_ann_postE_patInd_mem_Icc hM hA k (Bs i) ρ
  have hMi := SCClock.ClockData.restrictB_valid hM (Bs i)
  have hAi : A ∩ Bs i ∈ indepSets (M.restrictB (Bs i)).G (M.restrictB (Bs i)).S :=
    c37_ann_indep_inter hA (Bs i)
  have hmb := c37_ann_postE_patInd_mem_Icc hMi hAi k (Bs i) ρ
  unfold devP patM patMb
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

/-- Uniform bounds `0 ≤ sDev ≤ |X_g| · 2^(d+2)` (`SCCLKHARD-design.md:776`). -/
theorem c37_ann_sDev_bounds {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) (u : V → ℝ) (ε : ℝ)
    (hM : (hardExp P l u ε).Valid) {A : Finset V}
    (hA : A ∈ indepSets (hardExp P l u ε).G (hardExp P l u ε).S) (k : ℕ) :
    0 ≤ sDev (hardExp P l u ε) (sepRoots P l) (SCClkRows.nbH P l) A k ∧
      sDev (hardExp P l u ε) (sepRoots P l) (SCClkRows.nbH P l) A k ≤
        ((sepRoots P l).card : ℝ) * (2 : ℝ) ^ (d + 2) := by
  set M := hardExp P l u ε
  set J := sepRoots P l
  set Bs := SCClkRows.nbH P l
  constructor
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  · calc sDev M J Bs A k
        ≤ ∑ i ∈ J, ∑ _ρ ∈ (Bs i).powerset, (1 : ℝ) := by
          refine sum_le_sum fun i _ => sum_le_sum fun ρ _ => ?_
          have h := c37_ann_devP_abs_le_one hM Bs hA k i ρ
          nlinarith [abs_le.mp h]
      _ ≤ ∑ _i ∈ J, (2 : ℝ) ^ (d + 2) := by
          refine sum_le_sum fun i _ => ?_
          rw [sum_const, nsmul_eq_mul, mul_one, card_powerset, Nat.cast_pow, Nat.cast_ofNat]
          exact pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (L.card_nbH_le P l i)
      _ = (J.card : ℝ) * (2 : ℝ) ^ (d + 2) := by rw [sum_const, nsmul_eq_mul]

/-- One-step oscillation bound for `sDev` via `postE_succ_sub_le_osc` (`SCCLKHARD-design.md:775`). -/
theorem c37_ann_sDev_succ_sub_le {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) (u : V → ℝ) (ε : ℝ)
    (hM : (hardExp P l u ε).Valid) {A : Finset V}
    (hA : A ∈ indepSets (hardExp P l u ε).G (hardExp P l u ε).S)
    (hεn : 2 * ((SCClkRows.extV P l).card : ℝ) * ε ≤ 1) (k : ℕ) :
    |sDev (hardExp P l u ε) (sepRoots P l) (SCClkRows.nbH P l) A (k + 1) -
        sDev (hardExp P l u ε) (sepRoots P l) (SCClkRows.nbH P l) A k| ≤
      8 * (((sepRoots P l).card : ℝ) * (2 : ℝ) ^ (d + 2)) *
        ((SCClkRows.extV P l).card : ℝ) * ε := by
  set M := hardExp P l u ε
  set J := sepRoots P l
  set Bs := SCClkRows.nbH P l
  set n : ℝ := ((SCClkRows.extV P l).card : ℝ)
  have hε0 : 0 ≤ ε := hM.eps_nonneg
  have hterm : ∀ i ∈ J, ∀ ρ ∈ (Bs i).powerset,
      |devP M Bs A (k + 1) i ρ ^ 2 - devP M Bs A k i ρ ^ 2| ≤ 8 * n * ε := by
    intro i _ ρ _
    have hpat : ∀ I ∈ indepSets M.G M.S, (0 : ℝ) ≤ patInd (Bs i) ρ I ∧ patInd (Bs i) ρ I ≤ 1 := by
      intro I _; unfold patInd; split_ifs <;> norm_num
    have h1 : |patM M Bs A (k + 1) i ρ - patM M Bs A k i ρ| ≤ 2 * n * ε := by
      have hosc := SCClock.ClockData.postE_succ_sub_le_osc hM hA hεn k (patInd (Bs i) ρ) hpat
      have hun := SCClock.ClockData.unannOcc_le_card hM hA k
      calc |patM M Bs A (k + 1) i ρ - patM M Bs A k i ρ|
          ≤ 2 * ε * (1 - 0) * M.unannOcc A k := hosc
        _ ≤ 2 * ε * (1 - 0) * n := by
            have : (M.unannOcc A k) ≤ n := hun
            nlinarith
        _ = 2 * n * ε := by ring
    have hMi := SCClock.ClockData.restrictB_valid hM (Bs i)
    have hAi : A ∩ Bs i ∈ indepSets (M.restrictB (Bs i)).G (M.restrictB (Bs i)).S :=
      c37_ann_indep_inter hA (Bs i)
    have h2 : |patMb M Bs A (k + 1) i ρ - patMb M Bs A k i ρ| ≤ 2 * n * ε := by
      have hosc := SCClock.ClockData.postE_succ_sub_le_osc hMi hAi hεn k (patInd (Bs i) ρ) hpat
      have hun := SCClock.ClockData.unannOcc_le_card hMi hAi k
      calc |patMb M Bs A (k + 1) i ρ - patMb M Bs A k i ρ|
          ≤ 2 * ε * (1 - 0) * (M.restrictB (Bs i)).unannOcc (A ∩ Bs i) k := hosc
        _ ≤ 2 * ε * (1 - 0) * n := by
            have : ((M.restrictB (Bs i)).unannOcc (A ∩ Bs i) k) ≤ n := hun
            nlinarith
        _ = 2 * n * ε := by ring
    have hdiff : |devP M Bs A (k + 1) i ρ - devP M Bs A k i ρ| ≤ 4 * n * ε := by
      have eq : devP M Bs A (k + 1) i ρ - devP M Bs A k i ρ =
          (patM M Bs A (k + 1) i ρ - patM M Bs A k i ρ) -
            (patMb M Bs A (k + 1) i ρ - patMb M Bs A k i ρ) := by
        unfold devP; ring
      rw [eq]
      exact (abs_sub _ _).trans (by linarith)
    have hsum : |devP M Bs A (k + 1) i ρ + devP M Bs A k i ρ| ≤ 2 := by
      have ha := c37_ann_devP_abs_le_one hM Bs hA (k + 1) i ρ
      have hb := c37_ann_devP_abs_le_one hM Bs hA k i ρ
      exact (abs_add_le _ _).trans (by linarith)
    have hsq : devP M Bs A (k + 1) i ρ ^ 2 - devP M Bs A k i ρ ^ 2 =
        (devP M Bs A (k + 1) i ρ + devP M Bs A k i ρ) *
          (devP M Bs A (k + 1) i ρ - devP M Bs A k i ρ) := by ring
    rw [hsq, abs_mul]
    calc |devP M Bs A (k + 1) i ρ + devP M Bs A k i ρ| *
            |devP M Bs A (k + 1) i ρ - devP M Bs A k i ρ|
        ≤ 2 * (4 * n * ε) :=
          mul_le_mul hsum hdiff (abs_nonneg _) (by norm_num)
      _ = 8 * n * ε := by ring
  unfold sDev
  rw [← sum_sub_distrib]
  calc |∑ i ∈ J, (∑ ρ ∈ (Bs i).powerset, devP M Bs A (k + 1) i ρ ^ 2 -
          ∑ ρ ∈ (Bs i).powerset, devP M Bs A k i ρ ^ 2)|
      ≤ ∑ i ∈ J, |∑ ρ ∈ (Bs i).powerset, devP M Bs A (k + 1) i ρ ^ 2 -
          ∑ ρ ∈ (Bs i).powerset, devP M Bs A k i ρ ^ 2| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ J, ∑ ρ ∈ (Bs i).powerset,
          |devP M Bs A (k + 1) i ρ ^ 2 - devP M Bs A k i ρ ^ 2| := by
        refine sum_le_sum fun i _ => ?_
        rw [← sum_sub_distrib]
        exact abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ J, ∑ _ρ ∈ (Bs i).powerset, (8 * n * ε) :=
        sum_le_sum fun i hi => sum_le_sum fun ρ hρ => hterm i hi ρ hρ
    _ ≤ ∑ _i ∈ J, (2 : ℝ) ^ (d + 2) * (8 * n * ε) := by
        refine sum_le_sum fun i _ => ?_
        rw [sum_const, nsmul_eq_mul, card_powerset, Nat.cast_pow, Nat.cast_ofNat]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (L.card_nbH_le P l i)) (by positivity)
    _ = 8 * ((J.card : ℝ) * (2 : ℝ) ^ (d + 2)) * n * ε := by
        rw [sum_const, nsmul_eq_mul]; ring

/-- Lower bound on `π({y}|A,k)` from `transProb_single_bounds` and `transProb_empty_bounds`
(`SCCLKHARD-design.md:771`). -/
theorem c37_ann_blockKernel_ge {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) (u : V → ℝ) (ε : ℝ)
    (hM : (hardExp P l u ε).Valid) (hεn : 2 * ((SCClkRows.extV P l).card : ℝ) * ε ≤ 1)
    {A : Finset V} (hA : A ∈ indepSets (hardExp P l u ε).G (hardExp P l u ε).S)
    (k : ℕ) {i y : V} (hi : i ∈ sepRoots P l) (hyBi : y ∈ SCClkRows.nbH P l i) (hyA : y ∉ A) :
    ε * rateB (hardExp P l u ε) (sepRoots P l) (SCClkRows.nbH P l) A k y *
        (1 - ((SCClkRows.extV P l).card : ℝ) * ε) ^ (sepRoots P l).card ≤
      (hardExp P l u ε).blockKernel (sepRoots P l) (SCClkRows.nbH P l) A k {y} := by
  set M := hardExp P l u ε
  set J := sepRoots P l
  set Bs := SCClkRows.nbH P l
  set n : ℝ := ((SCClkRows.extV P l).card : ℝ)
  have hε0 : 0 ≤ ε := hM.eps_nonneg
  have h1ne : 0 ≤ 1 - n * ε := by
    have : 0 ≤ n * ε := mul_nonneg (Nat.cast_nonneg _) hε0
    linarith
  have hMi := SCClock.ClockData.restrictB_valid hM (Bs i)
  have hAi : A ∩ Bs i ∈ indepSets (M.restrictB (Bs i)).G (M.restrictB (Bs i)).S :=
    c37_ann_indep_inter hA (Bs i)
  have hyAi : y ∉ A ∩ Bs i := fun h => hyA (mem_inter.mp h).1
  have hrateB : rateB M J Bs A k y = (M.restrictB (Bs i)).postMean (A ∩ Bs i) k y := by
    rw [L.rateB_eq M hi hyBi A k, if_pos hyA]
  have hpbar0 : 0 ≤ rateB M J Bs A k y := by
    rw [hrateB]
    exact (SCClock.ClockData.postMean_mem_Icc hMi hAi k y).1
  have hsingle_inter : ({y} : Finset V) ∩ Bs i = {y} := by
    ext z; simp only [mem_inter, mem_singleton]; exact ⟨fun h => h.1, fun h => ⟨h, h ▸ hyBi⟩⟩
  have hsingle : ε * rateB M J Bs A k y * (1 - n * ε) ≤
      (M.restrictB (Bs i)).transProb (A ∩ Bs i) k ({y} ∩ Bs i) := by
    rw [hsingle_inter, hrateB]
    have hsb := SCClock.ClockData.transProb_single_bounds hMi (A ∩ Bs i) k hyBi hyAi
    have hsb2 : ε * (M.restrictB (Bs i)).postMean (A ∩ Bs i) k y -
        (M.restrictB (Bs i)).transProb (A ∩ Bs i) k {y} ≤
        ε * (M.restrictB (Bs i)).postMean (A ∩ Bs i) k y * (n * ε) := hsb.2
    linarith
  have hother : ∀ j ∈ J.erase i,
      1 - n * ε ≤ (M.restrictB (Bs j)).transProb (A ∩ Bs j) k ({y} ∩ Bs j) := by
    intro j hj
    have hjJ : j ∈ J := mem_of_mem_erase hj
    have hji : j ≠ i := ne_of_mem_erase hj
    have hyBj : y ∉ Bs j := fun h => hji (L.block_unique hjJ hi h hyBi)
    have hinter : ({y} : Finset V) ∩ Bs j = ∅ := by
      ext z; simp only [mem_inter, mem_singleton, notMem_empty, iff_false]
      rintro ⟨rfl, hz⟩; exact hyBj hz
    rw [hinter]
    have hMj := SCClock.ClockData.restrictB_valid hM (Bs j)
    have hAj : A ∩ Bs j ∈ indepSets (M.restrictB (Bs j)).G (M.restrictB (Bs j)).S :=
      c37_ann_indep_inter hA (Bs j)
    have heb := SCClock.ClockData.transProb_empty_bounds hMj hAj k
    have heb1 : 0 ≤ (M.restrictB (Bs j)).transProb (A ∩ Bs j) k ∅ -
        (1 - ε * (M.restrictB (Bs j)).unannOcc (A ∩ Bs j) k) := heb.1
    have hun := SCClock.ClockData.unannOcc_le_card hMj hAj k
    have hun' : (M.restrictB (Bs j)).unannOcc (A ∩ Bs j) k ≤ n := hun
    have hle : ε * (M.restrictB (Bs j)).unannOcc (A ∩ Bs j) k ≤ n * ε := by nlinarith
    linarith
  have hprod : (1 - n * ε) ^ (J.erase i).card ≤
      ∏ j ∈ J.erase i, (M.restrictB (Bs j)).transProb (A ∩ Bs j) k ({y} ∩ Bs j) := by
    calc (1 - n * ε) ^ (J.erase i).card
        = ∏ _j ∈ J.erase i, (1 - n * ε) := (prod_const (1 - n * ε)).symm
      _ ≤ ∏ j ∈ J.erase i, (M.restrictB (Bs j)).transProb (A ∩ Bs j) k ({y} ∩ Bs j) :=
          prod_le_prod₀ (fun _ _ => h1ne) hother
  unfold SCClock.ClockData.blockKernel
  rw [← mul_prod_erase J _ hi]
  calc ε * rateB M J Bs A k y * (1 - n * ε) ^ J.card
      = ε * rateB M J Bs A k y * (1 - n * ε) * (1 - n * ε) ^ (J.erase i).card := by
        rw [← card_erase_add_one hi, pow_succ']; ring
    _ ≤ (M.restrictB (Bs i)).transProb (A ∩ Bs i) k ({y} ∩ Bs i) *
          ∏ j ∈ J.erase i, (M.restrictB (Bs j)).transProb (A ∩ Bs j) k ({y} ∩ Bs j) :=
        mul_le_mul hsingle hprod (pow_nonneg h1ne _)
          (SCClock.ClockData.transProb_nonneg hMi _ _ _)

/-- When `¬ (0 < rateJ M A k y)`, the single-announcement transition weight vanishes
(`SCClockEst.lean:369`). -/
theorem c37_ann_transProb_eq_zero_of_not_pos {V : Type*} [DecidableEq V]
    {M : SCClock.ClockData V} (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S)
    (k : ℕ) {y : V} (hyB : y ∈ M.B) (hnot : ¬ 0 < rateJ M A k y) :
    M.transProb A k {y} = 0 := by
  by_cases hyA : y ∈ A
  · by_contra hne
    exact Finset.disjoint_left.mp (SCClock.ClockData.disjoint_of_transProb_ne_zero hne) hyA
      (mem_singleton_self y)
  · have hm0 : M.postMean A k y = 0 := by
      have hm_nn := (SCClock.ClockData.postMean_mem_Icc hM hA k y).1
      have hle : M.postMean A k y ≤ 0 := by
        simpa [rateJ, hyA] using not_lt.mp hnot
      linarith
    have hsb := SCClock.ClockData.transProb_single_bounds hM A k hyB hyA
    have hnn := SCClock.ClockData.transProb_nonneg hM A k {y}
    rw [hm0, mul_zero] at hsb
    linarith [hsb.1]

/-- Pure scalar combination of the three single-announcement bounds (`SCCLKHARD-design.md:769`). -/
theorem c37_ann_scalar_step
    {ν π ε p pbar c₀ c₁ γ₀ γ₁ S₀ S₁ S₁' MS n : ℝ} {m : ℕ}
    (hc₀ : 0 < c₀) (hc₁ : 0 < c₁) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hn0 : 0 ≤ n) (h2nε : 2 * n * ε ≤ 1)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hpbar0 : 0 < pbar) (hpbar_lb : c₁ ≤ pbar)
    (hν0 : 0 ≤ ν) (hν_le : ν ≤ ε * p)
    (hπ0 : 0 ≤ π) (hπ_ge : ε * pbar * (1 - n * ε) ^ m ≤ π)
    (hγ0 : 0 ≤ γ₀) (hγ_le1 : γ₀ ≤ 1) (hγ_dec : γ₁ ≤ γ₀)
    (hMS0 : 0 ≤ MS) (hS0 : 0 ≤ S₀) (hS1_le : S₁ ≤ MS) (hS1' : 0 ≤ S₁')
    (hS_osc : |S₁' - S₁| ≤ 8 * MS * n * ε) :
    ν ^ (1 + c₀) * π ^ (-c₀) * Real.exp (γ₁ * S₁' - γ₀ * S₀) ≤
      ε * (p * (p / pbar) ^ c₀ * Real.exp (γ₀ * (S₁ - S₀))) +
        ((1 / c₁) ^ c₀ * Real.exp MS) * (2 * c₀ * (m : ℝ) * n + 8 * MS * n) *
          Real.exp (2 * c₀ * (m : ℝ) * n + 8 * MS * n) * ε ^ 2 := by
  have hnε0 : 0 ≤ n * ε := mul_nonneg hn0 hε.le
  have h1ne_pos : 0 < 1 - n * ε := by linarith
  have hF1 : ν ^ (1 + c₀) ≤ ε ^ (1 + c₀) * p ^ (1 + c₀) := by
    calc ν ^ (1 + c₀) ≤ (ε * p) ^ (1 + c₀) := Real.rpow_le_rpow hν0 hν_le (by linarith)
      _ = ε ^ (1 + c₀) * p ^ (1 + c₀) := Real.mul_rpow hε.le hp0.le
  have hπ_lb_pos : 0 < ε * pbar * (1 - n * ε) ^ m :=
    mul_pos (mul_pos hε hpbar0) (pow_pos h1ne_pos m)
  have htail : ((1 - n * ε) ^ m) ^ (-c₀) ≤ Real.exp (2 * c₀ * (m : ℝ) * n * ε) := by
    have h := c37_ann_one_sub_pow_rpow_neg_le hnε0 (by linarith) hc₀.le m
    rwa [← mul_assoc] at h
  have hF2 : π ^ (-c₀) ≤ ε ^ (-c₀) * pbar ^ (-c₀) * Real.exp (2 * c₀ * (m : ℝ) * n * ε) := by
    calc π ^ (-c₀) ≤ (ε * pbar * (1 - n * ε) ^ m) ^ (-c₀) :=
          Real.rpow_le_rpow_of_nonpos hπ_lb_pos hπ_ge (by linarith)
      _ = (ε * pbar) ^ (-c₀) * ((1 - n * ε) ^ m) ^ (-c₀) :=
          Real.mul_rpow (mul_pos hε hpbar0).le (pow_nonneg h1ne_pos.le m)
      _ = ε ^ (-c₀) * pbar ^ (-c₀) * ((1 - n * ε) ^ m) ^ (-c₀) := by
          rw [Real.mul_rpow hε.le hpbar0.le]
      _ ≤ ε ^ (-c₀) * pbar ^ (-c₀) * Real.exp (2 * c₀ * (m : ℝ) * n * ε) :=
          mul_le_mul_of_nonneg_left htail
            (mul_nonneg (Real.rpow_nonneg hε.le _) (Real.rpow_nonneg hpbar0.le _))
  have hε_pow : ε ^ (1 + c₀) * ε ^ (-c₀) = ε := by
    rw [← Real.rpow_add hε, show (1 + c₀) + -c₀ = 1 by ring, Real.rpow_one]
  have hp_pow : p ^ (1 + c₀) * pbar ^ (-c₀) = p * (p / pbar) ^ c₀ := by
    rw [Real.rpow_add hp0, Real.rpow_one, Real.rpow_neg hpbar0.le,
      Real.div_rpow hp0.le hpbar0.le, div_eq_mul_inv]
    ring
  have hF12 : ν ^ (1 + c₀) * π ^ (-c₀) ≤
      ε * p * (p / pbar) ^ c₀ * Real.exp (2 * c₀ * (m : ℝ) * n * ε) := by
    calc ν ^ (1 + c₀) * π ^ (-c₀)
        ≤ (ε ^ (1 + c₀) * p ^ (1 + c₀)) *
            (ε ^ (-c₀) * pbar ^ (-c₀) * Real.exp (2 * c₀ * (m : ℝ) * n * ε)) :=
          mul_le_mul hF1 hF2 (Real.rpow_nonneg hπ0 _)
            (mul_nonneg (Real.rpow_nonneg hε.le _) (Real.rpow_nonneg hp0.le _))
      _ = (ε ^ (1 + c₀) * ε ^ (-c₀)) * (p ^ (1 + c₀) * pbar ^ (-c₀)) *
            Real.exp (2 * c₀ * (m : ℝ) * n * ε) := by ring
      _ = ε * p * (p / pbar) ^ c₀ * Real.exp (2 * c₀ * (m : ℝ) * n * ε) := by
          rw [hε_pow, hp_pow]; ring
  have hexp_arg : γ₁ * S₁' - γ₀ * S₀ ≤ γ₀ * (S₁ - S₀) + 8 * MS * n * ε := by
    have hdrop : γ₁ * S₁' ≤ γ₀ * S₁' := mul_le_mul_of_nonneg_right hγ_dec hS1'
    have hstep : γ₀ * (S₁' - S₁) ≤ |S₁' - S₁| := by
      calc γ₀ * (S₁' - S₁) ≤ γ₀ * |S₁' - S₁| := mul_le_mul_of_nonneg_left (le_abs_self _) hγ0
        _ ≤ 1 * |S₁' - S₁| := mul_le_mul_of_nonneg_right hγ_le1 (abs_nonneg _)
        _ = |S₁' - S₁| := one_mul _
    linarith
  have hF3 : Real.exp (γ₁ * S₁' - γ₀ * S₀) ≤
      Real.exp (γ₀ * (S₁ - S₀)) * Real.exp (8 * MS * n * ε) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr hexp_arg
  let Emain := p * (p / pbar) ^ c₀ * Real.exp (γ₀ * (S₁ - S₀))
  let D := 2 * c₀ * (m : ℝ) * n + 8 * MS * n
  let Bmain := (1 / c₁) ^ c₀ * Real.exp MS
  have hD0 : 0 ≤ D := by
    change 0 ≤ 2 * c₀ * (m : ℝ) * n + 8 * MS * n
    positivity
  have hEmain0 : 0 ≤ Emain :=
    mul_nonneg (mul_nonneg hp0.le (Real.rpow_nonneg (div_nonneg hp0.le hpbar0.le) c₀))
      (Real.exp_pos _).le
  have hEmain_le : Emain ≤ Bmain := by
    have hratio : p / pbar ≤ 1 / c₁ := div_le_div₀ zero_le_one hp1 hc₁ hpbar_lb
    have hratio_pow : (p / pbar) ^ c₀ ≤ (1 / c₁) ^ c₀ :=
      Real.rpow_le_rpow (div_nonneg hp0.le hpbar0.le) hratio hc₀.le
    have hdiff_le : γ₀ * (S₁ - S₀) ≤ MS := by
      have : S₁ - S₀ ≤ MS := by linarith
      calc γ₀ * (S₁ - S₀) ≤ γ₀ * MS := mul_le_mul_of_nonneg_left this hγ0
        _ ≤ 1 * MS := mul_le_mul_of_nonneg_right hγ_le1 hMS0
        _ = MS := one_mul MS
    have hp_ratio : p * (p / pbar) ^ c₀ ≤ (1 / c₁) ^ c₀ := by
      calc p * (p / pbar) ^ c₀ ≤ 1 * (1 / c₁) ^ c₀ :=
            mul_le_mul hp1 hratio_pow (Real.rpow_nonneg (div_nonneg hp0.le hpbar0.le) c₀)
              zero_le_one
        _ = (1 / c₁) ^ c₀ := one_mul _
    exact mul_le_mul hp_ratio (Real.exp_le_exp.mpr hdiff_le) (Real.exp_pos _).le
      (Real.rpow_nonneg (div_nonneg zero_le_one hc₁.le) c₀)
  have hexpD : Real.exp (D * ε) ≤ 1 + D * Real.exp D * ε := by
    calc Real.exp (D * ε)
        ≤ 1 + (D * ε) * Real.exp D :=
          c37_ann_exp_le_one_add (mul_nonneg hD0 hε.le) (mul_le_of_le_one_right hD0 hε1)
      _ = 1 + D * Real.exp D * ε := by ring
  have hF12_nn : 0 ≤ ε * p * (p / pbar) ^ c₀ * Real.exp (2 * c₀ * (m : ℝ) * n * ε) :=
    mul_nonneg (mul_nonneg (mul_nonneg hε.le hp0.le)
      (Real.rpow_nonneg (div_nonneg hp0.le hpbar0.le) c₀)) (Real.exp_pos _).le
  have hcoeff : Emain * D * Real.exp D ≤ Bmain * D * Real.exp D :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hEmain_le hD0) (Real.exp_pos D).le
  calc ν ^ (1 + c₀) * π ^ (-c₀) * Real.exp (γ₁ * S₁' - γ₀ * S₀)
      ≤ (ε * p * (p / pbar) ^ c₀ * Real.exp (2 * c₀ * (m : ℝ) * n * ε)) *
          (Real.exp (γ₀ * (S₁ - S₀)) * Real.exp (8 * MS * n * ε)) :=
        mul_le_mul hF12 hF3 (Real.exp_pos _).le hF12_nn
    _ = ε * Emain * (Real.exp (2 * c₀ * (m : ℝ) * n * ε) * Real.exp (8 * MS * n * ε)) := by
        dsimp only [Emain]; ring
    _ = ε * Emain * Real.exp (D * ε) := by
        rw [← Real.exp_add]; congr 2; dsimp only [D]; ring
    _ ≤ ε * Emain * (1 + D * Real.exp D * ε) :=
        mul_le_mul_of_nonneg_left hexpD (mul_nonneg hε.le hEmain0)
    _ = ε * Emain + Emain * D * Real.exp D * ε ^ 2 := by ring
    _ ≤ ε * Emain + Bmain * D * Real.exp D * ε ^ 2 :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ε))

/-- Frozen sub-node `c37_ann` in round-1 `PlanSig` signature (`SCCLKHARD-design.md:769`). -/
theorem c37_ann {d : ℕ} (hd : 2 ≤ d) (H_rate_lb : _root_.CritFPTAS.SCClkHard.RateLBStmt d) :
    C37AnnStmt d := by
  obtain ⟨c₁, hc₁, hrlb⟩ := H_rate_lb
  intro c₀ L0 hc₀ hL V _ _ P l u hu
  set J := sepRoots P l
  set Bs := SCClkRows.nbH P l
  set n : ℝ := ((SCClkRows.extV P l).card : ℝ)
  set MS : ℝ := (J.card : ℝ) * (2 : ℝ) ^ (d + 2)
  set D : ℝ := 2 * c₀ * (J.card : ℝ) * n + 8 * MS * n
  set Bmain : ℝ := (1 / c₁) ^ c₀ * Real.exp MS
  set Cy : ℝ := Bmain * D * Real.exp D
  have hMS0 : 0 ≤ MS := by positivity
  have hD0 : 0 ≤ D := by positivity
  have hBmain0 : 0 ≤ Bmain := by positivity
  have hCy0 : 0 ≤ Cy := by positivity
  refine ⟨((hardB P l).card : ℝ) * Cy, by positivity, fun ε hε hεn k hk A hA => ?_⟩
  set M := hardExp P l u ε
  have hgen_sum :
      ε * genAnn M J Bs c₀ (gam ε L0 k) A k + ((hardB P l).card : ℝ) * Cy * ε ^ 2 =
        ∑ y ∈ hardB P l,
          (ε * (if 0 < rateJ M A k y then
              rateJ M A k y * (rateJ M A k y / rateB M J Bs A k y) ^ c₀ *
                Real.exp (gam ε L0 k * (sDev M J Bs (insert y A) k - sDev M J Bs A k))
            else 0) + Cy * ε ^ 2) := by
    symm
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
    unfold genAnn
    rw [L.hardExp_B]
    ring
  rw [hgen_sum]
  refine sum_le_sum fun y hyB => ?_
  have hnpos : (1 : ℝ) ≤ n := by
    have : 1 ≤ (SCClkRows.extV P l).card :=
      Finset.card_pos.mpr ⟨y, L.hardB_subset_extV P l hyB⟩
    dsimp only [n]
    exact_mod_cast this
  have hε_half : ε ≤ 1 / 2 := by nlinarith
  have hε1 : ε < 1 := by linarith
  have hu_cube : u ∈ cube (SCForest.exX P l) := L.cube_of_isHardLabel hu
  have hM : M.Valid := L.hardExp_valid hd P l hu_cube hε.le hε1.le
  by_cases hpos : 0 < rateJ M A k y
  · rw [if_pos hpos]
    have hrlb_y := hrlb V P l u hu ε hε.le hε1 k hk A hA y hyB
    have hpbar_pos : 0 < rateB M J Bs A k y := hrlb_y.1.mp hpos
    have hpbar_lb : c₁ ≤ rateB M J Bs A k y := (hrlb_y.2 hpos).2
    unfold stepTerm
    by_cases hw0 : M.transProb A k {y} = 0
    · rw [if_pos hw0]
      have h1 : 0 ≤ ε * (rateJ M A k y * (rateJ M A k y / rateB M J Bs A k y) ^ c₀ *
          Real.exp (gam ε L0 k * (sDev M J Bs (insert y A) k - sDev M J Bs A k))) :=
        mul_nonneg hε.le (mul_nonneg (mul_nonneg hpos.le
          (Real.rpow_nonneg (div_nonneg hpos.le hpbar_pos.le) c₀)) (Real.exp_pos _).le)
      exact add_nonneg h1 (mul_nonneg hCy0 (sq_nonneg ε))
    · rw [if_neg hw0]
      obtain ⟨i, hi, hyBi⟩ := L.mem_hardB.mp hyB
      have hyA : y ∉ A := by
        intro h; simp [rateJ, h] at hpos
      have hp_eq : rateJ M A k y = M.postMean A k y := by simp [rateJ, hyA]
      have hp_le1 : rateJ M A k y ≤ 1 := by
        rw [hp_eq]
        exact (SCClock.ClockData.postMean_mem_Icc hM hA.1 k y).2
      have hyav : y ∈ M.avail A :=
        SCClock.ClockData.mem_avail_of_postMean_pos hM k hyA (hp_eq ▸ hpos)
      have hA'_ind : insert y A ∈ indepSets M.G M.S :=
        SCClock.ClockData.insert_mem_indep (M := M) (A := A) (z := y) hA.1 hyav
      have hunion : A ∪ {y} = insert y A := by rw [union_comm, ← insert_eq]
      have hν_le : M.transProb A k {y} ≤ ε * rateJ M A k y := by
        have hsb := SCClock.ClockData.transProb_single_bounds hM A k hyB hyA
        have hsb1 : 0 ≤ ε * rateJ M A k y - M.transProb A k {y} := by
          rw [hp_eq]; exact hsb.1
        linarith
      have hπ_nn : 0 ≤ M.blockKernel J Bs A k {y} :=
        Finset.prod_nonneg fun j _ =>
          SCClock.ClockData.transProb_nonneg (SCClock.ClockData.restrictB_valid hM (Bs j)) _ _ _
      have h1ε_nn : 0 ≤ 1 - ε := by linarith
      have h1ε_le1 : 1 - ε ≤ 1 := by linarith
      have hgam_nn : 0 ≤ gam ε L0 k := Real.rpow_nonneg (pow_nonneg h1ε_nn k) L0
      have hgam_le1 : gam ε L0 k ≤ 1 :=
        Real.rpow_le_one (pow_nonneg h1ε_nn k) (pow_le_one₀ h1ε_nn h1ε_le1) hL
      have hgam_dec : gam ε L0 (k + 1) ≤ gam ε L0 k := by
        unfold gam
        refine Real.rpow_le_rpow (pow_nonneg h1ε_nn (k + 1)) ?_ hL
        rw [pow_succ]
        exact mul_le_of_le_one_right (pow_nonneg h1ε_nn k) h1ε_le1
      rw [hunion]
      exact c37_ann_scalar_step hc₀ hc₁ hε hε1.le (Nat.cast_nonneg _) hεn hpos hp_le1
        hpbar_pos hpbar_lb (SCClock.ClockData.transProb_nonneg hM A k {y}) hν_le hπ_nn
        (c37_ann_blockKernel_ge P l u ε hM hεn hA.1 k hi hyBi hyA) hgam_nn hgam_le1 hgam_dec
        hMS0 (c37_ann_sDev_bounds P l u ε hM hA.1 k).1
        (c37_ann_sDev_bounds P l u ε hM hA'_ind k).2
        (c37_ann_sDev_bounds P l u ε hM hA'_ind (k + 1)).1
        (c37_ann_sDev_succ_sub_le P l u ε hM hA'_ind hεn k)
  · rw [if_neg hpos, mul_zero, zero_add]
    have h0 := c37_ann_transProb_eq_zero_of_not_pos hM hA.1 k hyB hpos
    unfold stepTerm
    rw [if_pos h0]
    exact mul_nonneg hCy0 (sq_nonneg ε)

/-! ## Self-contained `RateLBStmt` helper for `c37_ann_proof` -/

/-- Unannounced posterior occupancy equals the hard-core occupancy on `avail A` (`SCClock.lean:265`). -/
theorem c37_ann_postMean_eq_hcOcc {V : Type*} [DecidableEq V] {M : SCClock.ClockData V}
    (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ) {y : V} (hyA : y ∉ A) :
    M.postMean A k y = SCClock.hcOcc M.G (M.actK k) (M.avail A) y := by
  unfold SCClock.ClockData.postMean SCClock.hcOcc
  rw [SCClock.ClockData.postE_eq_hcE hM hA k]
  congr 1; funext J; unfold SCClock.occ; simp [mem_union, hyA]

/-- Unannounced posterior occupancy is positive iff available with positive activity (`SCClockEst.lean:127`). -/
theorem c37_ann_postMean_pos_iff {V : Type*} [DecidableEq V] {M : SCClock.ClockData V}
    (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ) {y : V} (hyA : y ∉ A) :
    0 < M.postMean A k y ↔ y ∈ M.avail A ∧ 0 < M.actK k y := by
  constructor
  · intro hpos
    have hyav := SCClock.ClockData.mem_avail_of_postMean_pos hM k hyA hpos
    refine ⟨hyav, lt_of_le_of_ne (SCClock.ClockData.actK_nonneg hM k y) fun h0 => ?_⟩
    rw [c37_ann_postMean_eq_hcOcc hM hA k hyA,
      SCClock.hcOcc_eq (SCClock.ClockData.actK_nonneg hM k) hyav, ← h0, zero_mul, zero_div] at hpos
    exact lt_irrefl 0 hpos
  · rintro ⟨hyav, hact⟩
    rw [c37_ann_postMean_eq_hcOcc hM hA k hyA,
      SCClock.hcOcc_eq (SCClock.ClockData.actK_nonneg hM k) hyav]
    have hZ1 := SCClock.Zw_pos (G := M.G) (SCClock.ClockData.actK_nonneg hM k)
      (delN M.G (M.avail A) y)
    have hZ2 := SCClock.Zw_pos (G := M.G) (SCClock.ClockData.actK_nonneg hM k) (M.avail A)
    positivity

/-- Availability of `y ∈ B_i` agrees between full and block posteriors (`proof/clocks.md:491`). -/
theorem c37_ann_avail_iff {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) (u : V → ℝ) (ε : ℝ) {A : Finset V}
    (hAsub : A ⊆ hardB P l) {i y : V} (hi : i ∈ sepRoots P l) (hy : y ∈ SCClkRows.nbH P l i) :
    y ∈ (hardExp P l u ε).avail A ↔
      y ∈ ((hardExp P l u ε).restrictB (SCClkRows.nbH P l i)).avail
        (A ∩ SCClkRows.nbH P l i) := by
  simp only [SCClock.ClockData.mem_avail, SCClock.ClockData.restrictB, L.hardExp_S, L.hardExp_G]
  constructor
  · rintro ⟨hS, hyA, hadj⟩
    exact ⟨hS, fun h => hyA (mem_inter.mp h).1, fun v hv => hadj v (mem_inter.mp hv).1⟩
  · rintro ⟨hS, hyAi, hadj⟩
    refine ⟨hS, fun hyA => hyAi (mem_inter.mpr ⟨hyA, hy⟩), fun v hv => ?_⟩
    by_cases hvBi : v ∈ SCClkRows.nbH P l i
    · exact hadj v (mem_inter.mpr ⟨hv, hvBi⟩)
    · obtain ⟨j, hj, hvj⟩ := L.mem_hardB.mp (hAsub hv)
      exact L.not_adj_GS hj hi (fun h => hvBi (h ▸ hvj)) hvj hy

/-- Discounted activities stay bounded by the initial bound (`SCClock.lean:73`). -/
theorem c37_ann_actK_le {V : Type*} [DecidableEq V] {M : SCClock.ClockData V} {lam : ℝ}
    (ha : ∀ v, 0 ≤ M.a v ∧ M.a v ≤ lam) (hε0 : 0 ≤ M.ε) (hε1 : M.ε ≤ 1) (k : ℕ) (v : V) :
    M.actK k v ≤ lam := by
  unfold SCClock.ClockData.actK
  split_ifs
  · have hpow : (1 - M.ε) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    calc M.a v * (1 - M.ε) ^ k ≤ M.a v * 1 := mul_le_mul_of_nonneg_left hpow (ha v).1
      _ = M.a v := mul_one _
      _ ≤ lam := (ha v).2
  · exact (ha v).2

/-- Inline `RateLBStmt d` for the unconditional skeleton theorem (`proof/clocks.md:491`). -/
theorem c37_ann_rate_lb {d : ℕ} (hd : 2 ≤ d) : RateLBStmt d := by
  refine ⟨lamc d * Real.exp (-1) / ((1 + lamc d) ^ (d + 1) + lamc d), ?_, ?_⟩
  · have hlam := lamc_pos hd; positivity
  · intro V _ _ P l u hu ε hε0 hε1 k hk A hA y hyB
    obtain ⟨i, hi, hyBi⟩ := L.mem_hardB.mp hyB
    set M := hardExp P l u ε
    set Bi := SCClkRows.nbH P l i
    set Mi := M.restrictB Bi
    have hu_cube := L.cube_of_isHardLabel hu
    have hM : M.Valid := L.hardExp_valid hd P l hu_cube hε0 hε1.le
    have hMi : Mi.Valid := SCClock.ClockData.restrictB_valid hM Bi
    have hAi_ind : A ∩ Bi ∈ indepSets Mi.G Mi.S := c37_ann_indep_inter hA.1 Bi
    rw [L.rateB_eq M hi hyBi A k]
    unfold rateJ
    by_cases hyA : y ∈ A
    · simp [hyA]
    · simp only [if_neg hyA, if_pos hyA]
      have hyAi : y ∉ A ∩ Bi := fun h => hyA (mem_inter.mp h).1
      have hact_eq : M.actK k y = Mi.actK k y := by
        unfold SCClock.ClockData.actK
        simp [M, Mi, Bi, SCClock.ClockData.restrictB, hyB, hyBi]
      have hact_val : M.actK k y = labAct P l u y * (1 - ε) ^ k := by
        unfold SCClock.ClockData.actK; simp [M, hyB]
      refine ⟨?_, ?_⟩
      · rw [c37_ann_postMean_pos_iff hM hA.1 k hyA, c37_ann_postMean_pos_iff hMi hAi_ind k hyAi,
          c37_ann_avail_iff P l u ε hA.2 hi hyBi, hact_eq]
      · intro hpos
        obtain ⟨hyav, hact_pos⟩ := (c37_ann_postMean_pos_iff hM hA.1 k hyA).mp hpos
        have hyav_i := (c37_ann_avail_iff P l u ε hA.2 hi hyBi).mp hyav
        have hlab : labAct P l u y = lamc d := by
          rcases L.labAct_hard hu y with h | h
          · exact h
          · rw [hact_val, h, zero_mul] at hact_pos; exact absurd hact_pos (lt_irrefl 0)
        have hact_lb : lamc d * Real.exp (-1) ≤ M.actK k y := by
          rw [hact_val, hlab]; exact mul_le_mul_of_nonneg_left hk (lamc_pos hd).le
        have hKpos : (0 : ℝ) < (1 + lamc d) ^ (d + 1) + lamc d := by
          have := lamc_pos hd; positivity
        have hM_le := c37_ann_actK_le (M := M) (L.labAct_nonneg_le hd hu_cube) hε0 hε1.le k
        have hMi_le := c37_ann_actK_le (M := Mi) (L.labAct_nonneg_le hd hu_cube) hε0 hε1.le k
        constructor
        · rw [c37_ann_postMean_eq_hcOcc hM hA.1 k hyA]
          exact (div_le_div_of_nonneg_right hact_lb hKpos.le).trans
            (SCClkRows.NP.rd_occ_lower P.GS P.GS_degree_le
              (SCClock.ClockData.actK_nonneg hM k) hM_le hyav)
        · rw [c37_ann_postMean_eq_hcOcc hMi hAi_ind k hyAi]
          exact (div_le_div_of_nonneg_right (hact_eq ▸ hact_lb) hKpos.le).trans
            (SCClkRows.NP.rd_occ_lower P.GS P.GS_degree_le
              (SCClock.ClockData.actK_nonneg hMi k) hMi_le hyav_i)

end N

/-- Frozen sub-node `c37_ann` in the skeleton namespace (`SCClkHardSubNodes.lean:35`). -/
theorem c37_ann_proof {d : ℕ} (hd : 2 ≤ d) : C37AnnStmt d :=
  N.c37_ann hd (N.c37_ann_rate_lb hd)

end SCClkHard
end CritFPTAS
