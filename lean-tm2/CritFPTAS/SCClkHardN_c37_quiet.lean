import CritFPTAS.SCClkHardSubDefs
import CritFPTAS.snclockFinal

/-!
# CLOCKS-HARD sub-node `c37_quiet` (proof; obligation `scclkhard`)

Proves `SCClkHard.C37QuietStmt d` (`SCClkHardSubDefs.lean:119`, `SCClkHardSubNodes.lean:30`,
`proof/clocks.md:504`), providing `N.c37_quiet` and `c37_quiet_proof`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkHard
namespace N

open Finset SCScores SCClock

/-! ## Elementary scalar bounds -/

/-- Upper quadratic bound for `exp`: for `0 ≤ B` and `t ≤ B`, `exp t ≤ 1 + t + exp B * t^2`. -/
theorem c37_quiet_exp_le {B t : ℝ} (hB : 0 ≤ B) (ht : t ≤ B) :
    Real.exp t ≤ 1 + t + Real.exp B * t ^ 2 := by
  have h1B : 1 ≤ Real.exp B := Real.one_le_exp hB
  by_cases h1 : |t| ≤ 1
  · have h := Real.abs_exp_sub_one_sub_id_le h1
    have hle : Real.exp t - 1 - t ≤ t ^ 2 := (le_abs_self _).trans h
    nlinarith [sq_nonneg t]
  · push Not at h1
    by_cases ht0 : t ≤ 0
    · have htm1 : t < -1 := by
        rw [abs_of_nonpos ht0] at h1
        linarith
      have hexp : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr ht0
      nlinarith [sq_nonneg t]
    · push Not at ht0
      have ht1 : 1 < t := by
        rw [abs_of_pos ht0] at h1
        exact h1
      have hexp : Real.exp t ≤ Real.exp B := Real.exp_le_exp.mpr ht
      have hsq : 1 ≤ t ^ 2 := by nlinarith
      have hmul : Real.exp B ≤ Real.exp B * t ^ 2 := by nlinarith [Real.exp_pos B]
      linarith

/-- Two-sided bound for `log (1 - x)` on `[0, 1/2]`. -/
theorem c37_quiet_log_one_sub_bounds {x : ℝ} (_hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -x - 2 * x ^ 2 ≤ Real.log (1 - x) ∧ Real.log (1 - x) ≤ -x := by
  have hpos : 0 < 1 - x := by linarith
  constructor
  · have hinv : 0 < (1 - x)⁻¹ := inv_pos.mpr hpos
    have h1 := Real.log_le_sub_one_of_pos hinv
    rw [Real.log_inv] at h1
    have h2 : (1 - x)⁻¹ - 1 ≤ x + 2 * x ^ 2 := by
      rw [sub_le_iff_le_add, inv_eq_one_div, div_le_iff₀ hpos]
      nlinarith [sq_nonneg x]
    linarith
  · have h1 := Real.log_le_sub_one_of_pos hpos
    linarith

/-- Properties of `gam ε L k = ((1 - ε)^k)^L` and `(1 - ε)^L` for `ε ∈ [0, 1/2]`, `L ≥ 0`. -/
theorem c37_quiet_gam_props {ε L : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 2) (hL : 0 ≤ L) (k : ℕ) :
    (0 ≤ gam ε L k ∧ gam ε L k ≤ 1) ∧
    gam ε L (k + 1) = gam ε L k * (1 - ε) ^ L ∧
    |(1 - ε) ^ L - 1| ≤ 2 * L * ε ∧
    |(1 - ε) ^ L - 1 + L * ε| ≤ (2 * L + 4 * L ^ 2) * ε ^ 2 := by
  have h1ε : 0 < 1 - ε := by linarith
  have hpow0 : 0 ≤ (1 - ε) ^ k := pow_nonneg h1ε.le k
  have hpow1 : (1 - ε) ^ k ≤ 1 := pow_le_one₀ h1ε.le (by linarith)
  have hgam0 : 0 ≤ gam ε L k := Real.rpow_nonneg hpow0 L
  have hgam1 : gam ε L k ≤ 1 := Real.rpow_le_one hpow0 hpow1 hL
  have hstep : gam ε L (k + 1) = gam ε L k * (1 - ε) ^ L := by
    unfold gam
    rw [pow_succ, Real.mul_rpow hpow0 h1ε.le]
  set t := L * Real.log (1 - ε) with ht_def
  have hrpow : (1 - ε) ^ L = Real.exp t := by
    rw [Real.rpow_def_of_pos h1ε, ht_def, mul_comm]
  have hlog := c37_quiet_log_one_sub_bounds hε0 hε1
  have ht_lo : -L * ε - 2 * L * ε ^ 2 ≤ t := by
    rw [ht_def]; nlinarith
  have ht_hi : t ≤ -L * ε := by
    rw [ht_def]; nlinarith
  have ht_nonpos : t ≤ 0 := by nlinarith
  have ht_neg_le : -t ≤ 2 * L * ε := by nlinarith
  have ht_sq : t ^ 2 ≤ 4 * L ^ 2 * ε ^ 2 := by
    have hnn : 0 ≤ -t := by linarith
    have hsq : (-t) ^ 2 ≤ (2 * L * ε) ^ 2 := by nlinarith
    nlinarith
  have hexp_lo : 1 + t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
  have hexp_hi : Real.exp t ≤ 1 + t + t ^ 2 := by
    have := c37_quiet_exp_le (B := 0) le_rfl ht_nonpos
    simpa using this
  have hexp_le1 : Real.exp t ≤ 1 := Real.exp_le_one_iff.mpr ht_nonpos
  refine ⟨⟨hgam0, hgam1⟩, hstep, ?_, ?_⟩
  · rw [hrpow, abs_le]
    constructor <;> linarith
  · rw [hrpow, abs_le]
    constructor <;> nlinarith

/-! ## Posterior pattern, covariance, rate, and jump identities -/

/-- Pattern indicator lies in `[0, 1]` (`SCClkHardDefs.lean:133`). -/
theorem c37_quiet_patInd_mem_Icc {V : Type*} [DecidableEq V] (B' ρ I : Finset V) :
    0 ≤ patInd B' ρ I ∧ patInd B' ρ I ≤ 1 := by
  unfold patInd
  split_ifs <;> norm_num

/-- Posterior probability of a pattern indicator lies in `[0, 1]` (`SCClock.lean:288`). -/
theorem c37_quiet_postE_patInd_mem_Icc {V : Type*} [DecidableEq V] {M : ClockData V}
    (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ) (B' ρ : Finset V) :
    0 ≤ M.postE A k (patInd B' ρ) ∧ M.postE A k (patInd B' ρ) ≤ 1 := by
  have h1 := ClockData.sum_postLaw hM hA k
  unfold ClockData.postE
  constructor
  · exact Finset.sum_nonneg fun I _ =>
      mul_nonneg (ClockData.postLaw_nonneg hM A k I) (c37_quiet_patInd_mem_Icc B' ρ I).1
  · calc ∑ I ∈ indepSets M.G M.S, M.postLaw A k I * patInd B' ρ I
        ≤ ∑ I ∈ indepSets M.G M.S, M.postLaw A k I := Finset.sum_le_sum fun I _ => by
          have hnn := ClockData.postLaw_nonneg hM A k I
          have hle := (c37_quiet_patInd_mem_Icc B' ρ I).2
          nlinarith
      _ = 1 := h1

/-- Posterior covariance with an occupancy indicator equals rate times pin jump (`SCClock.lean:805`). -/
theorem c37_quiet_postCov_eq_pin_jump {V : Type*} [DecidableEq V] {M : ClockData V}
    (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ)
    (f : Finset V → ℝ) (y : V) :
    M.postE A k (fun I => f I * occ y I) - M.postE A k f * M.postMean A k y =
      if y ∉ A ∧ 0 < M.postMean A k y then
        M.postMean A k y * (M.postE (insert y A) k f - M.postE A k f)
      else 0 := by
  by_cases hyA : y ∈ A
  · rw [if_neg (fun h => h.1 hyA)]
    have hsupp : ∀ I ∈ indepSets M.G M.S, M.postLaw A k I ≠ 0 → y ∈ I := by
      intro I _ h
      unfold ClockData.postLaw at h
      split_ifs at h with hI
      · exact hI.1 hyA
      · exact absurd rfl h
    have h1 : M.postE A k (fun I => f I * occ y I) = M.postE A k f := by
      unfold ClockData.postE
      refine Finset.sum_congr rfl fun I hI => ?_
      by_cases h0 : M.postLaw A k I = 0
      · simp [h0]
      · simp [occ, hsupp I hI h0]
    have h2 : M.postMean A k y = 1 := by
      rw [← ClockData.sum_postLaw hM hA k]
      unfold ClockData.postMean ClockData.postE
      refine Finset.sum_congr rfl fun I hI => ?_
      by_cases h0 : M.postLaw A k I = 0
      · simp [h0]
      · simp [occ, hsupp I hI h0]
    rw [h1, h2]
    ring
  · have hpin := ClockData.postE_pin hM hA k hyA f
    have hcomm : (fun I => f I * occ y I) = (fun I => occ y I * f I) := by
      funext I; ring
    rw [hcomm, hpin]
    by_cases hpos : 0 < M.postMean A k y
    · rw [if_pos ⟨hyA, hpos⟩]; ring
    · rw [if_neg (fun h => hpos h.2)]
      have hnn := (ClockData.postMean_mem_Icc hM hA k y).1
      have hzero : M.postMean A k y = 0 := le_antisymm (not_lt.mp hpos) hnn
      rw [hzero]; ring

/-- Joint covariance term matches `rateJ * jumpJ` (`SCClkHardDefs.lean:155,163`). -/
theorem c37_quiet_postCov_eq_rateJ_mul_jumpJ {V : Type*} [DecidableEq V] {ι : Type*}
    {M : ClockData V} (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ)
    (Bs : ι → Finset V) (i : ι) (ρ : Finset V) (y : V) :
    M.postE A k (fun I => patInd (Bs i) ρ I * occ y I) -
        M.postE A k (patInd (Bs i) ρ) * M.postMean A k y =
      rateJ M A k y * jumpJ M Bs A k i ρ y := by
  rw [c37_quiet_postCov_eq_pin_jump hM hA k (patInd (Bs i) ρ) y]
  unfold jumpJ rateJ patM
  by_cases hyA : y ∈ A
  · simp [hyA]
  · by_cases hpos : 0 < M.postMean A k y
    · simp [hyA, hpos]
    · simp [hyA, hpos]

/-- Block covariance term matches `rateB * jumpB` on `B_i` (`SCClkHardDefs.lean:159,168`). -/
theorem c37_quiet_postCov_eq_rateB_mul_jumpB {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) {M : ClockData V} (hM : M.Valid)
    {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ)
    {i : V} (hi : i ∈ sepRoots P l) (ρ : Finset V) {y : V} (hy : y ∈ SCClkRows.nbH P l i) :
    (M.restrictB (SCClkRows.nbH P l i)).postE (A ∩ SCClkRows.nbH P l i) k
          (fun I => patInd (SCClkRows.nbH P l i) ρ I * occ y I) -
        (M.restrictB (SCClkRows.nbH P l i)).postE (A ∩ SCClkRows.nbH P l i) k
            (patInd (SCClkRows.nbH P l i) ρ) *
          (M.restrictB (SCClkRows.nbH P l i)).postMean (A ∩ SCClkRows.nbH P l i) k y =
      rateB M (sepRoots P l) (SCClkRows.nbH P l) A k y *
        jumpB M (sepRoots P l) (SCClkRows.nbH P l) A k i ρ y := by
  set Bi := SCClkRows.nbH P l i
  set Mi := M.restrictB Bi
  have hMi : Mi.Valid := ClockData.restrictB_valid hM Bi
  have hAi : A ∩ Bi ∈ indepSets Mi.G Mi.S := by
    have hA' := mem_indepSets.mp hA
    exact mem_indepSets.mpr ⟨Finset.inter_subset_left.trans hA'.1,
      ClockData.isIndep_mono Finset.inter_subset_left hA'.2⟩
  rw [c37_quiet_postCov_eq_pin_jump hMi hAi k (patInd Bi ρ) y]
  unfold jumpB patMb
  rw [SCClkHard.L.rateB_eq M hi hy A k]
  change (if y ∉ A ∩ Bi ∧ 0 < Mi.postMean (A ∩ Bi) k y then
      Mi.postMean (A ∩ Bi) k y *
        (Mi.postE (insert y (A ∩ Bi)) k (patInd Bi ρ) - Mi.postE (A ∩ Bi) k (patInd Bi ρ))
      else 0) =
    (if y ∉ A then Mi.postMean (A ∩ Bi) k y else 0) *
      (if y ∈ Bi ∧ 0 < (if y ∉ A then Mi.postMean (A ∩ Bi) k y else 0) then
        Mi.postE (insert y A ∩ Bi) k (patInd Bi ρ) - Mi.postE (A ∩ Bi) k (patInd Bi ρ) else 0)
  have hyAi : y ∈ A ∩ Bi ↔ y ∈ A := by
    simp [Finset.mem_inter, hy]
  by_cases hyA : y ∈ A
  · have hyAi' : y ∈ A ∩ Bi := hyAi.mpr hyA
    simp [hyA, hyAi']
  · have hyAi' : y ∉ A ∩ Bi := fun h => hyA (hyAi.mp h)
    by_cases hpos : 0 < Mi.postMean (A ∩ Bi) k y
    · simp only [hyA, hyAi', hy, hpos, not_false_eq_true, and_self, ↓reduceIte]
      rw [Finset.insert_inter_of_mem hy]
    · simp [hyA, hyAi', hpos]

/-- Sum of `rateJ` over `M.B` equals `M.unannOcc A k` (`SCClkHardDefs.lean:155`). -/
theorem c37_quiet_sum_rateJ {V : Type*} [DecidableEq V] (M : ClockData V) (A : Finset V) (k : ℕ) :
    ∑ y ∈ M.B, rateJ M A k y = M.unannOcc A k := by
  unfold rateJ ClockData.unannOcc
  rw [Finset.sdiff_eq_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hyA : y ∈ A <;> simp [hyA]

/-- Sum of `rateB` over `B` equals the sum of block `unannOcc` (`SCClkHardDefs.lean:159`). -/
theorem c37_quiet_sum_rateB {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) (M : ClockData V) (A : Finset V) (k : ℕ) :
    ∑ y ∈ hardB P l, rateB M (sepRoots P l) (SCClkRows.nbH P l) A k y =
      ∑ i ∈ sepRoots P l,
        (M.restrictB (SCClkRows.nbH P l i)).unannOcc (A ∩ SCClkRows.nbH P l i) k := by
  unfold hardB
  rw [Finset.sum_biUnion (L.pairwiseDisjoint_nbH P l)]
  refine Finset.sum_congr rfl fun i hi => ?_
  unfold ClockData.unannOcc
  rw [ClockData.restrictB_B, Finset.sdiff_eq_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [SCClkHard.L.rateB_eq M hi hy A k]
  by_cases hyA : y ∈ A <;> simp [Finset.mem_inter, hy, hyA]

/-- Block `unannOcc` is bounded by block size, and their sum by `|extV|`. -/
theorem c37_quiet_block_unannOcc_bounds {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) {M : ClockData V} (hM : M.Valid)
    (hMS : M.S = SCClkRows.extV P l) {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ) :
    (∀ i ∈ sepRoots P l,
      0 ≤ (M.restrictB (SCClkRows.nbH P l i)).unannOcc (A ∩ SCClkRows.nbH P l i) k ∧
      (M.restrictB (SCClkRows.nbH P l i)).unannOcc (A ∩ SCClkRows.nbH P l i) k ≤
        ((SCClkRows.nbH P l i).card : ℝ) ∧
      (M.restrictB (SCClkRows.nbH P l i)).unannOcc (A ∩ SCClkRows.nbH P l i) k ≤
        ((SCClkRows.extV P l).card : ℝ)) ∧
    ∑ i ∈ sepRoots P l,
        (M.restrictB (SCClkRows.nbH P l i)).unannOcc (A ∩ SCClkRows.nbH P l i) k ≤
      ((SCClkRows.extV P l).card : ℝ) := by
  have hper : ∀ i ∈ sepRoots P l,
      0 ≤ (M.restrictB (SCClkRows.nbH P l i)).unannOcc (A ∩ SCClkRows.nbH P l i) k ∧
      (M.restrictB (SCClkRows.nbH P l i)).unannOcc (A ∩ SCClkRows.nbH P l i) k ≤
        ((SCClkRows.nbH P l i).card : ℝ) ∧
      (M.restrictB (SCClkRows.nbH P l i)).unannOcc (A ∩ SCClkRows.nbH P l i) k ≤
        ((SCClkRows.extV P l).card : ℝ) := by
    intro i hi
    set Bi := SCClkRows.nbH P l i
    set Mi := M.restrictB Bi
    have hMi : Mi.Valid := ClockData.restrictB_valid hM Bi
    have hAi : A ∩ Bi ∈ indepSets Mi.G Mi.S := by
      have hA' := mem_indepSets.mp hA
      exact mem_indepSets.mpr ⟨Finset.inter_subset_left.trans hA'.1,
        ClockData.isIndep_mono Finset.inter_subset_left hA'.2⟩
    refine ⟨?_, ?_, ?_⟩
    · unfold ClockData.unannOcc
      exact Finset.sum_nonneg fun z _ => (ClockData.postMean_mem_Icc hMi hAi k z).1
    · calc Mi.unannOcc (A ∩ Bi) k
          = ∑ z ∈ Bi \ (A ∩ Bi), Mi.postMean (A ∩ Bi) k z := rfl
        _ ≤ ∑ _z ∈ Bi \ (A ∩ Bi), (1 : ℝ) :=
            Finset.sum_le_sum fun z _ => (ClockData.postMean_mem_Icc hMi hAi k z).2
        _ = ((Bi \ (A ∩ Bi)).card : ℝ) := by simp
        _ ≤ (Bi.card : ℝ) := by exact_mod_cast Finset.card_le_card Finset.sdiff_subset
    · have hle := ClockData.unannOcc_le_card hMi hAi k
      change Mi.unannOcc (A ∩ Bi) k ≤ (M.S.card : ℝ) at hle
      rwa [hMS] at hle
  refine ⟨hper, ?_⟩
  calc ∑ i ∈ sepRoots P l,
          (M.restrictB (SCClkRows.nbH P l i)).unannOcc (A ∩ SCClkRows.nbH P l i) k
      ≤ ∑ i ∈ sepRoots P l, ((SCClkRows.nbH P l i).card : ℝ) :=
        Finset.sum_le_sum fun i hi => (hper i hi).2.1
    _ = (((sepRoots P l).biUnion (SCClkRows.nbH P l)).card : ℝ) := by
        rw [← Nat.cast_sum, Finset.card_biUnion (L.pairwiseDisjoint_nbH P l)]
    _ ≤ ((SCClkRows.extV P l).card : ℝ) := by
        exact_mod_cast Finset.card_le_card (L.hardB_subset_extV P l)

/-- Joint jump matrix entries have modulus at most `1` (`SCClkHardDefs.lean:163`). -/
theorem c37_quiet_abs_jumpJ_le_one {V : Type*} [DecidableEq V] {ι : Type*}
    {M : ClockData V} (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ)
    (Bs : ι → Finset V) (i : ι) (ρ : Finset V) (y : V) :
    |jumpJ M Bs A k i ρ y| ≤ 1 := by
  unfold jumpJ
  split_ifs with hrate
  · unfold rateJ at hrate
    have hyA : y ∉ A := by
      intro hyA
      simp [hyA] at hrate
    have hpos : 0 < M.postMean A k y := by simpa [hyA] using hrate
    have hyav : y ∈ M.avail A := ClockData.mem_avail_of_postMean_pos hM k hyA hpos
    have hAins : insert y A ∈ indepSets M.G M.S := ClockData.insert_mem_indep hA hyav
    have h1 := c37_quiet_postE_patInd_mem_Icc hM hAins k (Bs i) ρ
    have h2 := c37_quiet_postE_patInd_mem_Icc hM hA k (Bs i) ρ
    unfold patM
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · simp

/-- Block jump matrix entries have modulus at most `1` (`SCClkHardDefs.lean:168`). -/
theorem c37_quiet_abs_jumpB_le_one {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) {M : ClockData V} (hM : M.Valid)
    {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ)
    {i : V} (hi : i ∈ sepRoots P l) (ρ : Finset V) (y : V) :
    |jumpB M (sepRoots P l) (SCClkRows.nbH P l) A k i ρ y| ≤ 1 := by
  set Bi := SCClkRows.nbH P l i
  set Mi := M.restrictB Bi
  unfold jumpB
  split_ifs with h
  · rcases h with ⟨hyBi, hrate⟩
    have hMi : Mi.Valid := ClockData.restrictB_valid hM Bi
    have hAi : A ∩ Bi ∈ indepSets Mi.G Mi.S := by
      have hA' := mem_indepSets.mp hA
      exact mem_indepSets.mpr ⟨Finset.inter_subset_left.trans hA'.1,
        ClockData.isIndep_mono Finset.inter_subset_left hA'.2⟩
    rw [L.rateB_eq M hi hyBi A k] at hrate
    have hyA : y ∉ A := by
      intro hyA
      simp [hyA] at hrate
    have hpos : 0 < Mi.postMean (A ∩ Bi) k y := by simpa [hyA] using hrate
    have hyAi : y ∉ A ∩ Bi := fun hmem => hyA (Finset.mem_inter.mp hmem).1
    have hyav : y ∈ Mi.avail (A ∩ Bi) := ClockData.mem_avail_of_postMean_pos hMi k hyAi hpos
    have hAi_ins : insert y A ∩ Bi ∈ indepSets Mi.G Mi.S := by
      rw [Finset.insert_inter_of_mem hyBi]
      exact ClockData.insert_mem_indep hAi hyav
    have h1 := c37_quiet_postE_patInd_mem_Icc hMi hAi_ins k Bi ρ
    have h2 := c37_quiet_postE_patInd_mem_Icc hMi hAi k Bi ρ
    change |Mi.postE (insert y A ∩ Bi) k (patInd Bi ρ) - Mi.postE (A ∩ Bi) k (patInd Bi ρ)| ≤ 1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · simp

/-- `|devP| ≤ 1` for every separated root and pattern (`SCClkHardDefs.lean:147`). -/
theorem c37_quiet_abs_devP_le_one {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) {M : ClockData V} (hM : M.Valid)
    {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ) (i : V) (ρ : Finset V) :
    |devP M (SCClkRows.nbH P l) A k i ρ| ≤ 1 := by
  set Bi := SCClkRows.nbH P l i
  set Mi := M.restrictB Bi
  have hMi : Mi.Valid := ClockData.restrictB_valid hM Bi
  have hAi : A ∩ Bi ∈ indepSets Mi.G Mi.S := by
    have hA' := mem_indepSets.mp hA
    exact mem_indepSets.mpr ⟨Finset.inter_subset_left.trans hA'.1,
      ClockData.isIndep_mono Finset.inter_subset_left hA'.2⟩
  have h1 := c37_quiet_postE_patInd_mem_Icc hM hA k Bi ρ
  have h2 := c37_quiet_postE_patInd_mem_Icc hMi hAi k Bi ρ
  unfold devP patM patMb
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Uniform bounds on `sDev` and `|driftS|` (`SCClkHardDefs.lean:151,175`). -/
theorem c37_quiet_sDev_and_driftS_bounds {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) {M : ClockData V} (hM : M.Valid)
    (hMB : M.B = hardB P l)
    {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ) :
    let Smax : ℝ := ∑ i ∈ sepRoots P l, ((SCClkRows.nbH P l i).powerset.card : ℝ)
    (0 ≤ sDev M (sepRoots P l) (SCClkRows.nbH P l) A k ∧
      sDev M (sepRoots P l) (SCClkRows.nbH P l) A k ≤ Smax) ∧
    |driftS M (sepRoots P l) (SCClkRows.nbH P l) A k| ≤
      4 * ((SCClkRows.extV P l).card : ℝ) * Smax := by
  intro Smax
  have hS0 : 0 ≤ sDev M (sepRoots P l) (SCClkRows.nbH P l) A k :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hS1 : sDev M (sepRoots P l) (SCClkRows.nbH P l) A k ≤ Smax := by
    unfold sDev
    refine Finset.sum_le_sum fun i _ => ?_
    calc ∑ ρ ∈ (SCClkRows.nbH P l i).powerset, devP M (SCClkRows.nbH P l) A k i ρ ^ 2
        ≤ ∑ _ρ ∈ (SCClkRows.nbH P l i).powerset, (1 : ℝ) := Finset.sum_le_sum fun ρ _ => by
          have hd := c37_quiet_abs_devP_le_one P l hM hA k i ρ
          rw [← sq_abs]
          nlinarith [abs_nonneg (devP M (SCClkRows.nbH P l) A k i ρ)]
      _ = ((SCClkRows.nbH P l i).powerset.card : ℝ) := by simp
  have hBcard : (M.B.card : ℝ) ≤ ((SCClkRows.extV P l).card : ℝ) := by
    rw [hMB]
    exact_mod_cast Finset.card_le_card (L.hardB_subset_extV P l)
  have hdrift : |driftS M (sepRoots P l) (SCClkRows.nbH P l) A k| ≤
      4 * ((SCClkRows.extV P l).card : ℝ) * Smax := by
    unfold driftS
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have houter : |∑ i ∈ sepRoots P l, ∑ ρ ∈ (SCClkRows.nbH P l i).powerset,
        devP M (SCClkRows.nbH P l) A k i ρ *
          ∑ y ∈ M.B, (rateB M (sepRoots P l) (SCClkRows.nbH P l) A k y *
              jumpB M (sepRoots P l) (SCClkRows.nbH P l) A k i ρ y -
            rateJ M A k y * jumpJ M (SCClkRows.nbH P l) A k i ρ y)| ≤
        ∑ i ∈ sepRoots P l, ∑ ρ ∈ (SCClkRows.nbH P l i).powerset,
          (2 * ((SCClkRows.extV P l).card : ℝ)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ρ _ => ?_)
      rw [abs_mul]
      have hd1 := c37_quiet_abs_devP_le_one P l hM hA k i ρ
      have hinner : |∑ y ∈ M.B, (rateB M (sepRoots P l) (SCClkRows.nbH P l) A k y *
            jumpB M (sepRoots P l) (SCClkRows.nbH P l) A k i ρ y -
          rateJ M A k y * jumpJ M (SCClkRows.nbH P l) A k i ρ y)| ≤
          2 * ((SCClkRows.extV P l).card : ℝ) := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc ∑ y ∈ M.B, |rateB M (sepRoots P l) (SCClkRows.nbH P l) A k y *
                jumpB M (sepRoots P l) (SCClkRows.nbH P l) A k i ρ y -
              rateJ M A k y * jumpJ M (SCClkRows.nbH P l) A k i ρ y|
            ≤ ∑ _y ∈ M.B, (2 : ℝ) := Finset.sum_le_sum fun y hy => ?_
          _ = 2 * (M.B.card : ℝ) := by simp [mul_comm]
          _ ≤ 2 * ((SCClkRows.extV P l).card : ℝ) := by linarith
        have hyB : y ∈ hardB P l := by rwa [← hMB]
        obtain ⟨j, hj, hyj⟩ := L.mem_hardB.mp hyB
        have hrJ : |rateJ M A k y| ≤ 1 := by
          unfold rateJ
          split_ifs
          · simp
          · have hpm := ClockData.postMean_mem_Icc hM hA k y
            exact abs_le.mpr ⟨by linarith, hpm.2⟩
        have hrB : |rateB M (sepRoots P l) (SCClkRows.nbH P l) A k y| ≤ 1 := by
          rw [SCClkHard.L.rateB_eq M hj hyj A k]
          by_cases hyA : y ∈ A
          · simp [hyA]
          · rw [if_pos hyA]
            set Bj := SCClkRows.nbH P l j
            set Mj := M.restrictB Bj
            have hMj : Mj.Valid := ClockData.restrictB_valid hM Bj
            have hAj : A ∩ Bj ∈ indepSets Mj.G Mj.S := by
              have hA' := mem_indepSets.mp hA
              exact mem_indepSets.mpr ⟨Finset.inter_subset_left.trans hA'.1,
                ClockData.isIndep_mono Finset.inter_subset_left hA'.2⟩
            have hpm := ClockData.postMean_mem_Icc hMj hAj k y
            exact abs_le.mpr ⟨by linarith, hpm.2⟩
        have hjJ := c37_quiet_abs_jumpJ_le_one hM hA k (SCClkRows.nbH P l) i ρ y
        have hjB := c37_quiet_abs_jumpB_le_one P l hM hA k hi ρ y
        have h1 : |rateB M (sepRoots P l) (SCClkRows.nbH P l) A k y *
            jumpB M (sepRoots P l) (SCClkRows.nbH P l) A k i ρ y| ≤ 1 := by
          rw [abs_mul]; nlinarith [abs_nonneg (rateB M (sepRoots P l) (SCClkRows.nbH P l) A k y),
            abs_nonneg (jumpB M (sepRoots P l) (SCClkRows.nbH P l) A k i ρ y)]
        have h2 : |rateJ M A k y * jumpJ M (SCClkRows.nbH P l) A k i ρ y| ≤ 1 := by
          rw [abs_mul]; nlinarith [abs_nonneg (rateJ M A k y),
            abs_nonneg (jumpJ M (SCClkRows.nbH P l) A k i ρ y)]
        calc |rateB M (sepRoots P l) (SCClkRows.nbH P l) A k y *
                jumpB M (sepRoots P l) (SCClkRows.nbH P l) A k i ρ y -
              rateJ M A k y * jumpJ M (SCClkRows.nbH P l) A k i ρ y|
            ≤ |rateB M (sepRoots P l) (SCClkRows.nbH P l) A k y *
                jumpB M (sepRoots P l) (SCClkRows.nbH P l) A k i ρ y| +
              |rateJ M A k y * jumpJ M (SCClkRows.nbH P l) A k i ρ y| := abs_sub _ _
          _ ≤ 2 := by linarith
      have hnn_in : 0 ≤ 2 * ((SCClkRows.extV P l).card : ℝ) := by positivity
      calc |devP M (SCClkRows.nbH P l) A k i ρ| *
            |∑ y ∈ M.B, (rateB M (sepRoots P l) (SCClkRows.nbH P l) A k y *
                jumpB M (sepRoots P l) (SCClkRows.nbH P l) A k i ρ y -
              rateJ M A k y * jumpJ M (SCClkRows.nbH P l) A k i ρ y)|
          ≤ 1 * (2 * ((SCClkRows.extV P l).card : ℝ)) :=
            mul_le_mul hd1 hinner (abs_nonneg _) zero_le_one
        _ = 2 * ((SCClkRows.extV P l).card : ℝ) := one_mul _
    calc 2 * |∑ i ∈ sepRoots P l, ∑ ρ ∈ (SCClkRows.nbH P l i).powerset,
            devP M (SCClkRows.nbH P l) A k i ρ *
              ∑ y ∈ M.B, (rateB M (sepRoots P l) (SCClkRows.nbH P l) A k y *
                  jumpB M (sepRoots P l) (SCClkRows.nbH P l) A k i ρ y -
                rateJ M A k y * jumpJ M (SCClkRows.nbH P l) A k i ρ y)|
        ≤ 2 * ∑ i ∈ sepRoots P l, ∑ _ρ ∈ (SCClkRows.nbH P l i).powerset,
            (2 * ((SCClkRows.extV P l).card : ℝ)) := by linarith
      _ = 4 * ((SCClkRows.extV P l).card : ℝ) * Smax := by
          simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, Smax]
          ring
  exact ⟨⟨hS0, hS1⟩, hdrift⟩

/-! ## One-step expansions for the log-likelihood and `sDev` -/

/-- No-announcement log-likelihood upper bound (`SCClock.ClockData.transProb_empty_bounds`). -/
theorem c37_quiet_log_weights {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) {M : ClockData V} (hM : M.Valid)
    (hMS : M.S = SCClkRows.extV P l) (hMB : M.B = hardB P l)
    (hε0 : 0 ≤ M.ε) (hεn : 2 * ((SCClkRows.extV P l).card : ℝ) * M.ε ≤ 1)
    {c₀ : ℝ} (hc₀ : 0 < c₀) {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ) :
    0 < M.transProb A k ∅ ∧
    0 < M.blockKernel (sepRoots P l) (SCClkRows.nbH P l) A k ∅ ∧
    (1 + c₀) * Real.log (M.transProb A k ∅) -
        c₀ * Real.log (M.blockKernel (sepRoots P l) (SCClkRows.nbH P l) A k ∅) ≤
      M.ε * ∑ y ∈ M.B,
          (-rateJ M A k y - c₀ * (rateJ M A k y -
            rateB M (sepRoots P l) (SCClkRows.nbH P l) A k y)) +
        (1 + 3 * c₀) * ((SCClkRows.extV P l).card : ℝ) ^ 2 * M.ε ^ 2 := by
  set n : ℝ := ((SCClkRows.extV P l).card : ℝ)
  set PiJ := M.unannOcc A k
  set PiB : V → ℝ := fun i =>
    (M.restrictB (SCClkRows.nbH P l i)).unannOcc (A ∩ SCClkRows.nbH P l i) k
  set PiBar : ℝ := ∑ i ∈ sepRoots P l, PiB i
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hPi0 : 0 ≤ PiJ := by
    unfold PiJ ClockData.unannOcc
    exact Finset.sum_nonneg fun z _ => (ClockData.postMean_mem_Icc hM hA k z).1
  have hPile : PiJ ≤ n := by
    have h := ClockData.unannOcc_le_card hM hA k
    rwa [hMS] at h
  have hblk := c37_quiet_block_unannOcc_bounds P l hM hMS hA k
  have htr := ClockData.transProb_empty_bounds hM hA k
  have htr_pos : 0 < M.transProb A k ∅ := by
    have h1 : M.ε * PiJ ≤ 1 / 2 := by nlinarith
    linarith [htr.1]
  have htr_log : Real.log (M.transProb A k ∅) ≤ -M.ε * PiJ + n ^ 2 * M.ε ^ 2 := by
    have h1 := Real.log_le_sub_one_of_pos htr_pos
    have h2 : M.transProb A k ∅ - 1 ≤ -M.ε * PiJ + M.ε ^ 2 * n * PiJ := by
      have h' := htr.2
      rw [hMS] at h'
      linarith
    have h3 : M.ε ^ 2 * n * PiJ ≤ n ^ 2 * M.ε ^ 2 := by
      have : n * PiJ ≤ n ^ 2 := by nlinarith
      nlinarith [sq_nonneg M.ε]
    linarith
  have hfac_lb : ∀ i ∈ sepRoots P l,
      1 - M.ε * PiB i ≤
        (M.restrictB (SCClkRows.nbH P l i)).transProb (A ∩ SCClkRows.nbH P l i) k
          (∅ ∩ SCClkRows.nbH P l i) ∧
      0 < 1 - M.ε * PiB i ∧
      0 < (M.restrictB (SCClkRows.nbH P l i)).transProb (A ∩ SCClkRows.nbH P l i) k
          (∅ ∩ SCClkRows.nbH P l i) := by
    intro i hi
    set Bi := SCClkRows.nbH P l i
    set Mi := M.restrictB Bi
    have hMi : Mi.Valid := ClockData.restrictB_valid hM Bi
    have hAi : A ∩ Bi ∈ indepSets Mi.G Mi.S := by
      have hA' := mem_indepSets.mp hA
      exact mem_indepSets.mpr ⟨Finset.inter_subset_left.trans hA'.1,
        ClockData.isIndep_mono Finset.inter_subset_left hA'.2⟩
    have hti := ClockData.transProb_empty_bounds hMi hAi k
    have hti1 : 0 ≤ Mi.transProb (A ∩ Bi) k ∅ - (1 - M.ε * PiB i) := hti.1
    rw [Finset.empty_inter]
    have hle : M.ε * PiB i ≤ 1 / 2 := by nlinarith [(hblk.1 i hi).2.2]
    refine ⟨by linarith, by linarith, by linarith⟩
  have hbk_pos : 0 < M.blockKernel (sepRoots P l) (SCClkRows.nbH P l) A k ∅ := by
    unfold ClockData.blockKernel
    exact Finset.prod_pos fun i hi => (hfac_lb i hi).2.2
  have hbk_log : -M.ε * PiBar - 2 * n ^ 2 * M.ε ^ 2 ≤
      Real.log (M.blockKernel (sepRoots P l) (SCClkRows.nbH P l) A k ∅) := by
    unfold ClockData.blockKernel
    rw [Real.log_prod fun i hi => (hfac_lb i hi).2.2.ne']
    have hterm : ∀ i ∈ sepRoots P l,
        -M.ε * PiB i - 2 * (M.ε * PiB i) ^ 2 ≤
          Real.log ((M.restrictB (SCClkRows.nbH P l i)).transProb (A ∩ SCClkRows.nbH P l i) k
            (∅ ∩ SCClkRows.nbH P l i)) := by
      intro i hi
      have h0 : 0 ≤ M.ε * PiB i := mul_nonneg hε0 (hblk.1 i hi).1
      have hhalf : M.ε * PiB i ≤ 1 / 2 := by nlinarith [(hblk.1 i hi).2.2]
      have hlog1 := (c37_quiet_log_one_sub_bounds h0 hhalf).1
      have hmono := Real.log_le_log (hfac_lb i hi).2.1 (hfac_lb i hi).1
      linarith
    have hsum_sq : ∑ i ∈ sepRoots P l, (M.ε * PiB i) ^ 2 ≤ n ^ 2 * M.ε ^ 2 := by
      calc ∑ i ∈ sepRoots P l, (M.ε * PiB i) ^ 2
          ≤ ∑ i ∈ sepRoots P l, M.ε ^ 2 * (n * PiB i) := Finset.sum_le_sum fun i hi => by
            have h0 := (hblk.1 i hi).1
            have hle := (hblk.1 i hi).2.2
            have : PiB i ^ 2 ≤ n * PiB i := by nlinarith
            nlinarith [sq_nonneg M.ε]
        _ = M.ε ^ 2 * n * PiBar := by
            rw [← Finset.mul_sum, ← Finset.mul_sum]
            ring
        _ ≤ n ^ 2 * M.ε ^ 2 := by
            have h1 : n * PiBar ≤ n ^ 2 := by nlinarith [hblk.2]
            have h2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg M.ε)
            linarith
    have hsum_le : ∑ i ∈ sepRoots P l, (-M.ε * PiB i - 2 * (M.ε * PiB i) ^ 2) ≤
        ∑ i ∈ sepRoots P l,
          Real.log ((M.restrictB (SCClkRows.nbH P l i)).transProb (A ∩ SCClkRows.nbH P l i) k
            (∅ ∩ SCClkRows.nbH P l i)) := Finset.sum_le_sum hterm
    have hrew : ∑ i ∈ sepRoots P l, (-M.ε * PiB i - 2 * (M.ε * PiB i) ^ 2) =
        -M.ε * PiBar - 2 * ∑ i ∈ sepRoots P l, (M.ε * PiB i) ^ 2 := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linarith
  have hlin : ∑ y ∈ M.B,
      (-rateJ M A k y - c₀ * (rateJ M A k y -
        rateB M (sepRoots P l) (SCClkRows.nbH P l) A k y)) =
      -(1 + c₀) * PiJ + c₀ * PiBar := by
    have hsplit : ∀ y ∈ M.B,
        (-rateJ M A k y - c₀ * (rateJ M A k y -
          rateB M (sepRoots P l) (SCClkRows.nbH P l) A k y)) =
        -(1 + c₀) * rateJ M A k y +
          c₀ * rateB M (sepRoots P l) (SCClkRows.nbH P l) A k y := fun y _ => by ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      c37_quiet_sum_rateJ]
    rw [hMB, c37_quiet_sum_rateB]
  refine ⟨htr_pos, hbk_pos, ?_⟩
  rw [hlin]
  nlinarith

/-- One-step size and first-order expansion of `sDev` (`ClockData.postE_disc_expansion_osc`). -/
theorem c37_quiet_sDev_step {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) {M : ClockData V} (hM : M.Valid)
    (hMS : M.S = SCClkRows.extV P l) (hMB : M.B = hardB P l)
    (hε0 : 0 ≤ M.ε) (hεn : 2 * ((SCClkRows.extV P l).card : ℝ) * M.ε ≤ 1)
    {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ) :
    let n : ℝ := ((SCClkRows.extV P l).card : ℝ)
    let Smax : ℝ := ∑ i ∈ sepRoots P l, ((SCClkRows.nbH P l i).powerset.card : ℝ)
    |sDev M (sepRoots P l) (SCClkRows.nbH P l) A (k + 1) -
        sDev M (sepRoots P l) (SCClkRows.nbH P l) A k| ≤ 8 * n * Smax * M.ε ∧
    |sDev M (sepRoots P l) (SCClkRows.nbH P l) A (k + 1) -
        sDev M (sepRoots P l) (SCClkRows.nbH P l) A k -
        M.ε * driftS M (sepRoots P l) (SCClkRows.nbH P l) A k| ≤
      32 * n ^ 2 * Smax * M.ε ^ 2 := by
  intro n Smax
  have hεnM : 2 * (M.S.card : ℝ) * M.ε ≤ 1 := by rwa [hMS]
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hPile : M.unannOcc A k ≤ n := by
    have h := ClockData.unannOcc_le_card hM hA k
    rwa [hMS] at h
  have hblk := c37_quiet_block_unannOcc_bounds P l hM hMS hA k
  have hper : ∀ i ∈ sepRoots P l, ∀ ρ ∈ (SCClkRows.nbH P l i).powerset,
      |devP M (SCClkRows.nbH P l) A (k + 1) i ρ - devP M (SCClkRows.nbH P l) A k i ρ| ≤
        4 * n * M.ε ∧
      |(devP M (SCClkRows.nbH P l) A (k + 1) i ρ - devP M (SCClkRows.nbH P l) A k i ρ) -
          M.ε * ∑ y ∈ M.B, (rateB M (sepRoots P l) (SCClkRows.nbH P l) A k y *
              jumpB M (sepRoots P l) (SCClkRows.nbH P l) A k i ρ y -
            rateJ M A k y * jumpJ M (SCClkRows.nbH P l) A k i ρ y)| ≤
        8 * n ^ 2 * M.ε ^ 2 := by
    intro i hi ρ _
    set Bi := SCClkRows.nbH P l i
    set Mi := M.restrictB Bi
    have hMi : Mi.Valid := ClockData.restrictB_valid hM Bi
    have hAi : A ∩ Bi ∈ indepSets Mi.G Mi.S := by
      have hA' := mem_indepSets.mp hA
      exact mem_indepSets.mpr ⟨Finset.inter_subset_left.trans hA'.1,
        ClockData.isIndep_mono Finset.inter_subset_left hA'.2⟩
    have hεnMi : 2 * (Mi.S.card : ℝ) * Mi.ε ≤ 1 := hεnM
    have hoscM := ClockData.postE_succ_sub_le_osc hM hA hεnM k (patInd Bi ρ)
      (fun I _ => c37_quiet_patInd_mem_Icc Bi ρ I)
    have hoscMi := ClockData.postE_succ_sub_le_osc hMi hAi hεnMi k (patInd Bi ρ)
      (fun I _ => c37_quiet_patInd_mem_Icc Bi ρ I)
    have hexpM := ClockData.postE_disc_expansion_osc hM hA hεnM k (patInd Bi ρ)
      (fun I _ => c37_quiet_patInd_mem_Icc Bi ρ I)
    have hexpMi := ClockData.postE_disc_expansion_osc hMi hAi hεnMi k (patInd Bi ρ)
      (fun I _ => c37_quiet_patInd_mem_Icc Bi ρ I)
    have hsub : devP M (SCClkRows.nbH P l) A (k + 1) i ρ -
        devP M (SCClkRows.nbH P l) A k i ρ =
        (M.postE A (k + 1) (patInd Bi ρ) - M.postE A k (patInd Bi ρ)) -
        (Mi.postE (A ∩ Bi) (k + 1) (patInd Bi ρ) - Mi.postE (A ∩ Bi) k (patInd Bi ρ)) := by
      unfold devP patM patMb; ring
    have hstep1 : |M.postE A (k + 1) (patInd Bi ρ) - M.postE A k (patInd Bi ρ)| ≤ 2 * n * M.ε := by
      have : 2 * M.ε * (1 - 0) * M.unannOcc A k ≤ 2 * n * M.ε := by nlinarith
      exact hoscM.trans this
    have hstep2 : |Mi.postE (A ∩ Bi) (k + 1) (patInd Bi ρ) - Mi.postE (A ∩ Bi) k (patInd Bi ρ)| ≤
        2 * n * M.ε := by
      have hPi := (hblk.1 i hi).2.2
      have : 2 * Mi.ε * (1 - 0) * Mi.unannOcc (A ∩ Bi) k ≤ 2 * n * M.ε := by
        change 2 * M.ε * (1 - 0) * Mi.unannOcc (A ∩ Bi) k ≤ 2 * n * M.ε
        nlinarith
      exact hoscMi.trans this
    have hcovM : ∑ z ∈ M.B,
        (M.postE A k (fun I => patInd Bi ρ I * occ z I) -
          M.postE A k (patInd Bi ρ) * M.postMean A k z) =
        ∑ y ∈ M.B, rateJ M A k y * jumpJ M (SCClkRows.nbH P l) A k i ρ y :=
      Finset.sum_congr rfl fun y _ => c37_quiet_postCov_eq_rateJ_mul_jumpJ hM hA k _ i ρ y
    have hcovMi : ∑ z ∈ Mi.B,
        (Mi.postE (A ∩ Bi) k (fun I => patInd Bi ρ I * occ z I) -
          Mi.postE (A ∩ Bi) k (patInd Bi ρ) * Mi.postMean (A ∩ Bi) k z) =
        ∑ y ∈ M.B, rateB M (sepRoots P l) (SCClkRows.nbH P l) A k y *
          jumpB M (sepRoots P l) (SCClkRows.nbH P l) A k i ρ y := by
      have hsubB : Bi ⊆ M.B := by rw [hMB]; exact L.nbH_subset_hardB hi
      calc ∑ z ∈ Mi.B, (Mi.postE (A ∩ Bi) k (fun I => patInd Bi ρ I * occ z I) -
              Mi.postE (A ∩ Bi) k (patInd Bi ρ) * Mi.postMean (A ∩ Bi) k z)
          = ∑ y ∈ Bi, rateB M (sepRoots P l) (SCClkRows.nbH P l) A k y *
              jumpB M (sepRoots P l) (SCClkRows.nbH P l) A k i ρ y :=
            Finset.sum_congr rfl fun y hy => c37_quiet_postCov_eq_rateB_mul_jumpB P l hM hA k hi ρ hy
        _ = ∑ y ∈ M.B, rateB M (sepRoots P l) (SCClkRows.nbH P l) A k y *
              jumpB M (sepRoots P l) (SCClkRows.nbH P l) A k i ρ y := by
            refine Finset.sum_subset hsubB fun y _ hy => ?_
            unfold jumpB
            have hny : y ∉ SCClkRows.nbH P l i := hy
            simp [hny]
    rw [hcovM] at hexpM
    rw [hcovMi] at hexpMi
    have hexpM' : |M.postE A (k + 1) (patInd Bi ρ) - M.postE A k (patInd Bi ρ) +
        M.ε * ∑ y ∈ M.B, rateJ M A k y * jumpJ M (SCClkRows.nbH P l) A k i ρ y| ≤
        4 * n ^ 2 * M.ε ^ 2 := by
      have h1 : n * M.unannOcc A k ≤ n ^ 2 := by nlinarith
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg M.ε))
      have : 4 * (M.S.card : ℝ) * M.unannOcc A k * M.ε ^ 2 * (1 - 0) ≤ 4 * n ^ 2 * M.ε ^ 2 := by
        rw [hMS]; linarith
      exact hexpM.trans this
    have hexpMi' : |Mi.postE (A ∩ Bi) (k + 1) (patInd Bi ρ) - Mi.postE (A ∩ Bi) k (patInd Bi ρ) +
        M.ε * ∑ y ∈ M.B, rateB M (sepRoots P l) (SCClkRows.nbH P l) A k y *
          jumpB M (sepRoots P l) (SCClkRows.nbH P l) A k i ρ y| ≤
        4 * n ^ 2 * M.ε ^ 2 := by
      have hPi : Mi.unannOcc (A ∩ Bi) k ≤ n := (hblk.1 i hi).2.2
      have h1 : n * Mi.unannOcc (A ∩ Bi) k ≤ n ^ 2 := by nlinarith
      have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sq_nonneg M.ε))
      have : 4 * (Mi.S.card : ℝ) * Mi.unannOcc (A ∩ Bi) k * Mi.ε ^ 2 * (1 - 0) ≤
          4 * n ^ 2 * M.ε ^ 2 := by
        change 4 * (M.S.card : ℝ) * Mi.unannOcc (A ∩ Bi) k * M.ε ^ 2 * (1 - 0) ≤
          4 * n ^ 2 * M.ε ^ 2
        rw [hMS]; linarith
      exact hexpMi.trans this
    refine ⟨?_, ?_⟩
    · rw [hsub]
      exact (abs_sub _ _).trans (by linarith)
    · have hid : (devP M (SCClkRows.nbH P l) A (k + 1) i ρ -
            devP M (SCClkRows.nbH P l) A k i ρ) -
          M.ε * ∑ y ∈ M.B, (rateB M (sepRoots P l) (SCClkRows.nbH P l) A k y *
              jumpB M (sepRoots P l) (SCClkRows.nbH P l) A k i ρ y -
            rateJ M A k y * jumpJ M (SCClkRows.nbH P l) A k i ρ y) =
          (M.postE A (k + 1) (patInd Bi ρ) - M.postE A k (patInd Bi ρ) +
            M.ε * ∑ y ∈ M.B, rateJ M A k y * jumpJ M (SCClkRows.nbH P l) A k i ρ y) -
          (Mi.postE (A ∩ Bi) (k + 1) (patInd Bi ρ) - Mi.postE (A ∩ Bi) k (patInd Bi ρ) +
            M.ε * ∑ y ∈ M.B, rateB M (sepRoots P l) (SCClkRows.nbH P l) A k y *
              jumpB M (sepRoots P l) (SCClkRows.nbH P l) A k i ρ y) := by
        rw [hsub, Finset.sum_sub_distrib]; ring
      rw [hid]
      exact (abs_sub _ _).trans (by linarith)
  constructor
  · unfold sDev
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ sepRoots P l,
            |∑ ρ ∈ (SCClkRows.nbH P l i).powerset, devP M (SCClkRows.nbH P l) A (k + 1) i ρ ^ 2 -
              ∑ ρ ∈ (SCClkRows.nbH P l i).powerset, devP M (SCClkRows.nbH P l) A k i ρ ^ 2|
        ≤ ∑ i ∈ sepRoots P l, ∑ _ρ ∈ (SCClkRows.nbH P l i).powerset, (8 * n * M.ε) :=
          Finset.sum_le_sum fun i hi => by
            rw [← Finset.sum_sub_distrib]
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ρ hρ => ?_)
            have hfac : devP M (SCClkRows.nbH P l) A (k + 1) i ρ ^ 2 -
                devP M (SCClkRows.nbH P l) A k i ρ ^ 2 =
                (devP M (SCClkRows.nbH P l) A (k + 1) i ρ + devP M (SCClkRows.nbH P l) A k i ρ) *
                (devP M (SCClkRows.nbH P l) A (k + 1) i ρ - devP M (SCClkRows.nbH P l) A k i ρ) := by
              ring
            rw [hfac, abs_mul]
            have hsum_le : |devP M (SCClkRows.nbH P l) A (k + 1) i ρ +
                devP M (SCClkRows.nbH P l) A k i ρ| ≤ 2 :=
              (abs_add_le _ _).trans (by
                linarith [c37_quiet_abs_devP_le_one P l hM hA (k + 1) i ρ,
                  c37_quiet_abs_devP_le_one P l hM hA k i ρ])
            have hdiff_le := (hper i hi ρ hρ).1
            calc |devP M (SCClkRows.nbH P l) A (k + 1) i ρ + devP M (SCClkRows.nbH P l) A k i ρ| *
                  |devP M (SCClkRows.nbH P l) A (k + 1) i ρ - devP M (SCClkRows.nbH P l) A k i ρ|
                ≤ 2 * (4 * n * M.ε) := mul_le_mul hsum_le hdiff_le (abs_nonneg _) (by norm_num)
              _ = 8 * n * M.ε := by ring
      _ = 8 * n * Smax * M.ε := by
          simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, Smax]
          ring
  · have hrew : sDev M (sepRoots P l) (SCClkRows.nbH P l) A (k + 1) -
        sDev M (sepRoots P l) (SCClkRows.nbH P l) A k -
        M.ε * driftS M (sepRoots P l) (SCClkRows.nbH P l) A k =
        ∑ i ∈ sepRoots P l, ∑ ρ ∈ (SCClkRows.nbH P l i).powerset,
          (2 * devP M (SCClkRows.nbH P l) A k i ρ *
              ((devP M (SCClkRows.nbH P l) A (k + 1) i ρ - devP M (SCClkRows.nbH P l) A k i ρ) -
                M.ε * ∑ y ∈ M.B, (rateB M (sepRoots P l) (SCClkRows.nbH P l) A k y *
                    jumpB M (sepRoots P l) (SCClkRows.nbH P l) A k i ρ y -
                  rateJ M A k y * jumpJ M (SCClkRows.nbH P l) A k i ρ y)) +
            (devP M (SCClkRows.nbH P l) A (k + 1) i ρ - devP M (SCClkRows.nbH P l) A k i ρ) ^ 2) := by
      unfold sDev driftS
      rw [← mul_assoc, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      ring
    rw [hrew]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i ∈ sepRoots P l, |∑ ρ ∈ (SCClkRows.nbH P l i).powerset, _|
        ≤ ∑ i ∈ sepRoots P l, ∑ _ρ ∈ (SCClkRows.nbH P l i).powerset, (32 * n ^ 2 * M.ε ^ 2) :=
          Finset.sum_le_sum fun i hi =>
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ρ hρ => by
              have hp := hper i hi ρ hρ
              have hd := c37_quiet_abs_devP_le_one P l hM hA k i ρ
              have h1 : |2 * devP M (SCClkRows.nbH P l) A k i ρ *
                  ((devP M (SCClkRows.nbH P l) A (k + 1) i ρ - devP M (SCClkRows.nbH P l) A k i ρ) -
                    M.ε * ∑ y ∈ M.B, (rateB M (sepRoots P l) (SCClkRows.nbH P l) A k y *
                        jumpB M (sepRoots P l) (SCClkRows.nbH P l) A k i ρ y -
                      rateJ M A k y * jumpJ M (SCClkRows.nbH P l) A k i ρ y))| ≤
                  16 * n ^ 2 * M.ε ^ 2 := by
                rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
                have h2d : 2 * |devP M (SCClkRows.nbH P l) A k i ρ| ≤ 2 := by linarith
                calc 2 * |devP M (SCClkRows.nbH P l) A k i ρ| * |_|
                    ≤ 2 * (8 * n ^ 2 * M.ε ^ 2) :=
                      mul_le_mul h2d hp.2 (abs_nonneg _) (by norm_num)
                  _ = 16 * n ^ 2 * M.ε ^ 2 := by ring
              have h2 : |(devP M (SCClkRows.nbH P l) A (k + 1) i ρ -
                  devP M (SCClkRows.nbH P l) A k i ρ) ^ 2| ≤ 16 * n ^ 2 * M.ε ^ 2 := by
                rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
                have hnn := abs_nonneg (devP M (SCClkRows.nbH P l) A (k + 1) i ρ -
                  devP M (SCClkRows.nbH P l) A k i ρ)
                nlinarith [hp.1]
              exact (abs_add_le _ _).trans (by linarith))
      _ = 32 * n ^ 2 * Smax * M.ε ^ 2 := by
          simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, Smax]
          ring

/-- Empty-exterior case: `stepTerm = 1` and `genQuiet = 0` when `extV = ∅`. -/
theorem c37_quiet_empty_extV {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) (u : V → ℝ) (c₀ L ε : ℝ) (k : ℕ)
    (hemp : SCClkRows.extV P l = ∅) {A : Finset V} (hA : IsReach P l A) :
    stepTerm (hardExp P l u ε) (sepRoots P l) (SCClkRows.nbH P l) c₀ L A k ∅ = 1 ∧
    genQuiet (hardExp P l u ε) (sepRoots P l) (SCClkRows.nbH P l) c₀ L (gam ε L k) A k = 0 := by
  have hJ : sepRoots P l = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro i hi
    have : i ∈ SCClkRows.extV P l := SCClkHard.L.root_mem_extV (sepRoots_subset P l hi)
    rw [hemp] at this
    exact Finset.notMem_empty i this
  have hB : hardB P l = ∅ := by
    unfold hardB; rw [hJ]; simp
  have hA0 : A = ∅ := Finset.subset_empty.mp (hB ▸ hA.2)
  subst hA0
  set M := hardExp P l u ε
  have hMS : M.S = ∅ := hemp
  have hMB : M.B = ∅ := hB
  have hind : indepSets M.G M.S = {∅} := by
    ext I
    simp only [mem_indepSets, hMS, Finset.subset_empty, Finset.mem_singleton]
    constructor
    · exact fun h => h.1
    · rintro rfl
      exact ⟨rfl, fun x hx => absurd hx (Finset.notMem_empty x)⟩
  have hav : M.avail ∅ = ∅ := by
    rw [ClockData.avail_empty, hMS]
  have hZ : Zw M.G (M.actK k) (M.avail ∅) = 1 := by
    unfold Zw
    rw [hav, show indepSets M.G ∅ = {∅} from hMS ▸ hind]
    simp
  have htr : M.transProb ∅ k ∅ = 1 := by
    unfold ClockData.transProb
    rw [hind, Finset.sum_singleton]
    have hpl : M.postLaw ∅ k ∅ = 1 := by
      unfold ClockData.postLaw
      rw [if_pos ⟨Finset.Subset.refl _, by rw [hind]; simp⟩, hZ]
      simp
    have hsw : M.stepW ∅ ∅ ∅ = 1 := by
      unfold ClockData.stepW
      simp
    rw [hpl, hsw, mul_one]
  constructor
  · unfold stepTerm
    rw [htr, if_neg one_ne_zero]
    unfold ClockData.blockKernel sDev
    rw [hJ]
    simp only [Finset.prod_empty, Finset.sum_empty, Real.one_rpow, mul_zero, sub_self, Real.exp_zero,
      mul_one]
  · unfold genQuiet driftS sDev
    change (∑ y ∈ M.B, (-rateJ M ∅ k y - c₀ * (rateJ M ∅ k y -
        rateB M (sepRoots P l) (SCClkRows.nbH P l) ∅ k y))) +
      gam ε L k * (2 * ∑ i ∈ sepRoots P l, _) -
      L * gam ε L k * (∑ i ∈ sepRoots P l, _) = 0
    rw [hMB, hJ]
    simp only [Finset.sum_empty, mul_zero, add_zero, sub_zero]

/-- Pure scalar combination: if `E ≤ ε G + K1 ε²` and `|G| ≤ K2` with `ε ∈ (0, 1]`,
then `exp E ≤ 1 + ε G + (K1 + exp (K2 + K1) * (K2 + K1)²) ε²`. -/
theorem c37_quiet_exp_combine {E G K1 K2 ε : ℝ} (hK1 : 0 ≤ K1) (hK2 : 0 ≤ K2)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hE : E ≤ ε * G + K1 * ε ^ 2) (hG : |G| ≤ K2) :
    Real.exp E ≤ 1 + ε * G + (K1 + Real.exp (K2 + K1) * (K2 + K1) ^ 2) * ε ^ 2 := by
  set t : ℝ := ε * G + K1 * ε ^ 2
  have ht_abs : |t| ≤ (K2 + K1) * ε := by
    calc |ε * G + K1 * ε ^ 2|
        ≤ |ε * G| + |K1 * ε ^ 2| := abs_add_le _ _
      _ = ε * |G| + K1 * ε ^ 2 := by
          rw [abs_mul, abs_of_pos hε, abs_of_nonneg (mul_nonneg hK1 (sq_nonneg ε))]
      _ ≤ ε * K2 + K1 * ε := by
          have h1 : ε * |G| ≤ ε * K2 := mul_le_mul_of_nonneg_left hG hε.le
          have hε2 : ε ^ 2 ≤ ε := by nlinarith
          have h2 : K1 * ε ^ 2 ≤ K1 * ε := mul_le_mul_of_nonneg_left hε2 hK1
          linarith
      _ = (K2 + K1) * ε := by ring
  have ht_le : t ≤ K2 + K1 := by
    have : |t| ≤ K2 + K1 := ht_abs.trans (by nlinarith)
    exact (le_abs_self t).trans this
  have ht_sq : t ^ 2 ≤ (K2 + K1) ^ 2 * ε ^ 2 := by
    rw [← sq_abs]
    have hnn := abs_nonneg t
    nlinarith [ht_abs]
  calc Real.exp E
      ≤ Real.exp t := Real.exp_le_exp.mpr hE
    _ ≤ 1 + t + Real.exp (K2 + K1) * t ^ 2 := c37_quiet_exp_le (by linarith) ht_le
    _ ≤ 1 + (ε * G + K1 * ε ^ 2) + Real.exp (K2 + K1) * ((K2 + K1) ^ 2 * ε ^ 2) := by
        have := mul_le_mul_of_nonneg_left ht_sq (Real.exp_pos (K2 + K1)).le
        linarith
    _ = 1 + ε * G + (K1 + Real.exp (K2 + K1) * (K2 + K1) ^ 2) * ε ^ 2 := by ring

/-- Pure scalar bound for the one-step increment `γ' S' - γ S`. -/
theorem c37_quiet_gam_sDev_diff {γ γ' r S S' D L n Smax ε : ℝ}
    (hL : 0 ≤ L) (hε : 0 ≤ ε) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hγ' : γ' = γ * r)
    (hS0 : 0 ≤ S) (hS1 : S ≤ Smax)
    (hr1 : |r - 1| ≤ 2 * L * ε) (hr2 : |r - 1 + L * ε| ≤ (2 * L + 4 * L ^ 2) * ε ^ 2)
    (hstep1 : |S' - S| ≤ 8 * n * Smax * ε)
    (hstep2 : |S' - S - ε * D| ≤ 32 * n ^ 2 * Smax * ε ^ 2) :
    γ' * S' - γ * S ≤
      ε * (γ * D - L * γ * S) + (2 * L + 4 * L ^ 2 + 32 * n ^ 2 + 16 * L * n) * Smax * ε ^ 2 := by
  have hid : (γ' * S' - γ * S) - ε * (γ * D - L * γ * S) =
      γ * (r - 1 + L * ε) * S + γ * ((S' - S) - ε * D) + γ * (r - 1) * (S' - S) := by
    rw [hγ']; ring
  have h1 : |γ * (r - 1 + L * ε) * S| ≤ (2 * L + 4 * L ^ 2) * Smax * ε ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hγ0, abs_of_nonneg hS0]
    have h1a : γ * |r - 1 + L * ε| ≤ (2 * L + 4 * L ^ 2) * ε ^ 2 :=
      (mul_le_mul hγ1 hr2 (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    have hnn : 0 ≤ (2 * L + 4 * L ^ 2) * ε ^ 2 :=
      mul_nonneg (by nlinarith [sq_nonneg L]) (sq_nonneg ε)
    calc γ * |r - 1 + L * ε| * S
        ≤ ((2 * L + 4 * L ^ 2) * ε ^ 2) * Smax := mul_le_mul h1a hS1 hS0 hnn
      _ = (2 * L + 4 * L ^ 2) * Smax * ε ^ 2 := by ring
  have h2 : |γ * ((S' - S) - ε * D)| ≤ 32 * n ^ 2 * Smax * ε ^ 2 := by
    rw [abs_mul, abs_of_nonneg hγ0]
    exact (mul_le_mul hγ1 hstep2 (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
  have h3 : |γ * (r - 1) * (S' - S)| ≤ 16 * L * n * Smax * ε ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_nonneg hγ0]
    have h3a : γ * |r - 1| ≤ 2 * L * ε :=
      (mul_le_mul hγ1 hr1 (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
    calc γ * |r - 1| * |S' - S|
        ≤ (2 * L * ε) * (8 * n * Smax * ε) :=
          mul_le_mul h3a hstep1 (abs_nonneg _) (mul_nonneg (by linarith) hε)
      _ = 16 * L * n * Smax * ε ^ 2 := by ring
  have htot : |(γ' * S' - γ * S) - ε * (γ * D - L * γ * S)| ≤
      (2 * L + 4 * L ^ 2 + 32 * n ^ 2 + 16 * L * n) * Smax * ε ^ 2 := by
    rw [hid]
    refine (abs_add_le _ _).trans ?_
    refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
    linarith
  linarith [(le_abs_self _).trans htot]

/-- Uniform bound on `|genQuiet|` (`SCClkHardSubDefs.lean:64`). -/
theorem c37_quiet_abs_genQuiet_le {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) {M : ClockData V} (hM : M.Valid)
    (hMS : M.S = SCClkRows.extV P l) (hMB : M.B = hardB P l)
    {c₀ L γ : ℝ} (hc₀ : 0 < c₀) (hL : 0 ≤ L) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ) :
    |genQuiet M (sepRoots P l) (SCClkRows.nbH P l) c₀ L γ A k| ≤
      (1 + 2 * c₀) * ((SCClkRows.extV P l).card : ℝ) +
        (4 * ((SCClkRows.extV P l).card : ℝ) + L) *
          ∑ i ∈ sepRoots P l, ((SCClkRows.nbH P l i).powerset.card : ℝ) := by
  set n : ℝ := ((SCClkRows.extV P l).card : ℝ)
  set Smax : ℝ := ∑ i ∈ sepRoots P l, ((SCClkRows.nbH P l i).powerset.card : ℝ)
  have hPi0 : 0 ≤ M.unannOcc A k := by
    unfold ClockData.unannOcc
    exact Finset.sum_nonneg fun z _ => (ClockData.postMean_mem_Icc hM hA k z).1
  have hPile : M.unannOcc A k ≤ n := by
    have h := ClockData.unannOcc_le_card hM hA k
    rwa [hMS] at h
  have hblk := c37_quiet_block_unannOcc_bounds P l hM hMS hA k
  have hPibar0 : 0 ≤ ∑ i ∈ sepRoots P l,
      (M.restrictB (SCClkRows.nbH P l i)).unannOcc (A ∩ SCClkRows.nbH P l i) k :=
    Finset.sum_nonneg fun i hi => (hblk.1 i hi).1
  have hsd := c37_quiet_sDev_and_driftS_bounds P l hM hMB hA k
  have hlin : ∑ y ∈ M.B, (-rateJ M A k y - c₀ * (rateJ M A k y -
        rateB M (sepRoots P l) (SCClkRows.nbH P l) A k y)) =
      -(1 + c₀) * M.unannOcc A k +
        c₀ * ∑ i ∈ sepRoots P l,
          (M.restrictB (SCClkRows.nbH P l i)).unannOcc (A ∩ SCClkRows.nbH P l i) k := by
    have hsplit : ∀ y ∈ M.B,
        (-rateJ M A k y - c₀ * (rateJ M A k y -
          rateB M (sepRoots P l) (SCClkRows.nbH P l) A k y)) =
        -(1 + c₀) * rateJ M A k y +
          c₀ * rateB M (sepRoots P l) (SCClkRows.nbH P l) A k y := fun y _ => by ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      c37_quiet_sum_rateJ, hMB, c37_quiet_sum_rateB]
  unfold genQuiet
  rw [hlin]
  have h1a : |-(1 + c₀) * M.unannOcc A k| ≤ (1 + c₀) * n := by
    rw [abs_mul, abs_neg, abs_of_pos (by linarith), abs_of_nonneg hPi0]
    exact mul_le_mul_of_nonneg_left hPile (by linarith)
  have h1b : |c₀ * ∑ i ∈ sepRoots P l,
      (M.restrictB (SCClkRows.nbH P l i)).unannOcc (A ∩ SCClkRows.nbH P l i) k| ≤ c₀ * n := by
    rw [abs_mul, abs_of_pos hc₀, abs_of_nonneg hPibar0]
    exact mul_le_mul_of_nonneg_left hblk.2 hc₀.le
  have h1 : |-(1 + c₀) * M.unannOcc A k + c₀ * ∑ i ∈ sepRoots P l,
      (M.restrictB (SCClkRows.nbH P l i)).unannOcc (A ∩ SCClkRows.nbH P l i) k| ≤
      (1 + 2 * c₀) * n := (abs_add_le _ _).trans (by linarith)
  have h2 : |γ * driftS M (sepRoots P l) (SCClkRows.nbH P l) A k| ≤ 4 * n * Smax := by
    rw [abs_mul, abs_of_nonneg hγ0]
    exact (mul_le_mul hγ1 hsd.2 (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
  have h3 : |L * γ * sDev M (sepRoots P l) (SCClkRows.nbH P l) A k| ≤ L * Smax := by
    rw [abs_of_nonneg (mul_nonneg (mul_nonneg hL hγ0) hsd.1.1)]
    have hLγ : L * γ ≤ L := by nlinarith
    exact mul_le_mul hLγ hsd.1.2 hsd.1.1 hL
  have hrew : -(1 + c₀) * M.unannOcc A k +
      c₀ * ∑ i ∈ sepRoots P l,
        (M.restrictB (SCClkRows.nbH P l i)).unannOcc (A ∩ SCClkRows.nbH P l i) k +
      γ * driftS M (sepRoots P l) (SCClkRows.nbH P l) A k -
      L * γ * sDev M (sepRoots P l) (SCClkRows.nbH P l) A k =
      (-(1 + c₀) * M.unannOcc A k + c₀ * ∑ i ∈ sepRoots P l,
        (M.restrictB (SCClkRows.nbH P l i)).unannOcc (A ∩ SCClkRows.nbH P l i) k) +
      (γ * driftS M (sepRoots P l) (SCClkRows.nbH P l) A k -
        L * γ * sDev M (sepRoots P l) (SCClkRows.nbH P l) A k) := by ring
  rw [hrew]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add h1 (abs_sub _ _)).trans ?_
  linarith

/-! ## Frozen sub-node `c37_quiet` -/

/-- Frozen sub-node `c37_quiet` (`SCClkHardSubNodes.lean:30`, `proof/clocks.md:504`). -/
theorem c37_quiet {d : ℕ} (hd : 2 ≤ d) : C37QuietStmt d := by
  intro c₀ L hc₀ hL V _ _ P l u hu
  set n : ℝ := ((SCClkRows.extV P l).card : ℝ)
  set Smax : ℝ := ∑ i ∈ sepRoots P l, ((SCClkRows.nbH P l i).powerset.card : ℝ)
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hSmax0 : 0 ≤ Smax := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  set K1 : ℝ :=
    (1 + 3 * c₀) * n ^ 2 + (2 * L + 4 * L ^ 2 + 32 * n ^ 2 + 16 * L * n) * Smax
  set K2 : ℝ := (1 + 2 * c₀) * n + (4 * n + L) * Smax
  have hK1 : 0 ≤ K1 := by
    dsimp only [K1]
    have ha : 0 ≤ (1 + 3 * c₀) * n ^ 2 := mul_nonneg (by linarith) (sq_nonneg n)
    have hb : 0 ≤ 2 * L + 4 * L ^ 2 + 32 * n ^ 2 + 16 * L * n := by
      nlinarith [sq_nonneg L, sq_nonneg n]
    exact add_nonneg ha (mul_nonneg hb hSmax0)
  have hK2 : 0 ≤ K2 := by
    dsimp only [K2]
    exact add_nonneg (mul_nonneg (by linarith) hn0) (mul_nonneg (by linarith) hSmax0)
  set Cn : ℝ := K1 + Real.exp (K2 + K1) * (K2 + K1) ^ 2
  have hCn0 : 0 ≤ Cn := add_nonneg hK1 (mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
  refine ⟨Cn, hCn0, ?_⟩
  intro ε hε hεn k _hk A hA
  by_cases hemp : (SCClkRows.extV P l).card = 0
  · have hE := c37_quiet_empty_extV P l u c₀ L ε k (Finset.card_eq_zero.mp hemp) hA
    rw [hE.1, hE.2]
    nlinarith [sq_nonneg ε]
  · have hn1 : (1 : ℝ) ≤ n := by
      have : 1 ≤ (SCClkRows.extV P l).card := Nat.one_le_iff_ne_zero.mpr hemp
      show (1 : ℝ) ≤ ((SCClkRows.extV P l).card : ℝ)
      exact_mod_cast this
    have hεhalf : ε ≤ 1 / 2 := by nlinarith
    have hε1 : ε ≤ 1 := by linarith
    set M := hardExp P l u ε
    set J := sepRoots P l
    set Bs := SCClkRows.nbH P l
    have hM : M.Valid :=
      SCClkHard.L.hardExp_valid hd P l (SCClkHard.L.cube_of_isHardLabel hu) hε.le hε1
    have hAind : A ∈ indepSets M.G M.S := hA.1
    have hMS : M.S = SCClkRows.extV P l := rfl
    have hMB : M.B = hardB P l := rfl
    have hlog := c37_quiet_log_weights P l hM hMS hMB hε.le hεn hc₀ hAind k
    have hsstep := c37_quiet_sDev_step P l hM hMS hMB hε.le hεn hAind k
    have hsd := c37_quiet_sDev_and_driftS_bounds P l hM hMB hAind k
    have hgam := c37_quiet_gam_props hε.le hεhalf hL k
    have hΔγS := c37_quiet_gam_sDev_diff hL hε.le hgam.1.1 hgam.1.2 hgam.2.1
      hsd.1.1 hsd.1.2 hgam.2.2.1 hgam.2.2.2 hsstep.1 hsstep.2
    have hG_abs : |genQuiet M J Bs c₀ L (gam ε L k) A k| ≤ K2 :=
      c37_quiet_abs_genQuiet_le P l hM hMS hMB hc₀ hL hgam.1.1 hgam.1.2 hAind k
    set E : ℝ := (1 + c₀) * Real.log (M.transProb A k ∅) -
        c₀ * Real.log (M.blockKernel J Bs A k ∅) +
        (gam ε L (k + 1) * sDev M J Bs A (k + 1) - gam ε L k * sDev M J Bs A k)
    have hstep_eq : stepTerm M J Bs c₀ L A k ∅ = Real.exp E := by
      unfold stepTerm
      rw [if_neg hlog.1.ne', Finset.union_empty]
      rw [Real.rpow_def_of_pos hlog.1, Real.rpow_def_of_pos hlog.2.1,
        ← Real.exp_add, ← Real.exp_add]
      congr 1
      change Real.log (M.transProb A k ∅) * (1 + c₀) +
          Real.log (M.blockKernel J Bs A k ∅) * -c₀ +
          (gam ε L (k + 1) * sDev M J Bs A (k + 1) - gam ε L k * sDev M J Bs A k) = E
      dsimp only [E]
      ring
    have hlog' : (1 + c₀) * Real.log (M.transProb A k ∅) -
        c₀ * Real.log (M.blockKernel J Bs A k ∅) ≤
        ε * ∑ y ∈ M.B, (-rateJ M A k y - c₀ * (rateJ M A k y - rateB M J Bs A k y)) +
        (1 + 3 * c₀) * n ^ 2 * ε ^ 2 := hlog.2.2
    have hE_le : E ≤ ε * genQuiet M J Bs c₀ L (gam ε L k) A k + K1 * ε ^ 2 := by
      dsimp only [E, K1]
      unfold genQuiet
      linarith [hlog', hΔγS]
    rw [hstep_eq]
    exact c37_quiet_exp_combine hK1 hK2 hε hε1 hE_le hG_abs

end N

/-- Frozen sub-node `c37_quiet` in the skeleton namespace (`SCClkHardSubNodes.lean:30`). -/
theorem c37_quiet_proof {d : ℕ} (hd : 2 ≤ d) : C37QuietStmt d :=
  N.c37_quiet hd

end SCClkHard
end CritFPTAS
