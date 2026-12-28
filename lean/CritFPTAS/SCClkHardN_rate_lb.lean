import CritFPTAS.SCClkHardLib
import CritFPTAS.SCClockEst
import CritFPTAS.SCClkRowsRd

/-!
# CLOCKS-HARD node `rate_lb` (proof; obligation `scclkhard`)

Proves `SCClkHard.RateLBStmt d` (`SCClkHardDefs.lean:328`, `SCClkHardNodes.lean:90`,
`proof/clocks.md:491`), providing `N.rate_lb` and `rate_lb_proof`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkHard
namespace N

open Finset SCScores

/-- Unannounced posterior occupancy equals the hard-core occupancy on `M.avail A` (`SCClock.lean:265`). -/
theorem rate_lb_postMean_eq_hcOcc {V : Type*} [DecidableEq V] {M : SCClock.ClockData V}
    (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ) {y : V} (hyA : y ∉ A) :
    M.postMean A k y = SCClock.hcOcc M.G (M.actK k) (M.avail A) y := by
  unfold SCClock.ClockData.postMean SCClock.hcOcc
  rw [SCClock.ClockData.postE_eq_hcE hM hA k]
  congr 1
  funext J
  unfold SCClock.occ
  simp [mem_union, hyA]

/-- Unannounced posterior occupancy is positive iff `y` is available with positive activity (`SCClockEst.lean:127`). -/
theorem rate_lb_postMean_pos_iff {V : Type*} [DecidableEq V] {M : SCClock.ClockData V}
    (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ) {y : V} (hyA : y ∉ A) :
    0 < M.postMean A k y ↔ y ∈ M.avail A ∧ 0 < M.actK k y := by
  constructor
  · intro hpos
    have hyav := SCClock.ClockData.mem_avail_of_postMean_pos hM k hyA hpos
    refine ⟨hyav, ?_⟩
    rw [rate_lb_postMean_eq_hcOcc hM hA k hyA,
      SCClock.hcOcc_eq (SCClock.ClockData.actK_nonneg hM k) hyav] at hpos
    refine lt_of_le_of_ne (SCClock.ClockData.actK_nonneg hM k y) ?_
    intro h0
    rw [← h0, zero_mul, zero_div] at hpos
    exact lt_irrefl 0 hpos
  · rintro ⟨hyav, hact⟩
    rw [rate_lb_postMean_eq_hcOcc hM hA k hyA,
      SCClock.hcOcc_eq (SCClock.ClockData.actK_nonneg hM k) hyav]
    have hZ1 := SCClock.Zw_pos (G := M.G) (SCClock.ClockData.actK_nonneg hM k)
      (delN M.G (M.avail A) y)
    have hZ2 := SCClock.Zw_pos (G := M.G) (SCClock.ClockData.actK_nonneg hM k) (M.avail A)
    positivity

/-- Availability of `y ∈ B_i` agrees between the full and block posteriors (`proof/clocks.md:491`). -/
theorem rate_lb_avail_iff {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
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
      have hji : j ≠ i := fun h => hvBi (h ▸ hvj)
      exact L.not_adj_GS hj hi hji hvj hy

/-- Discounted activities stay bounded by the initial activity bound (`SCClock.lean:73`). -/
theorem rate_lb_actK_le {V : Type*} [DecidableEq V] {M : SCClock.ClockData V} {lam : ℝ}
    (ha : ∀ v, 0 ≤ M.a v ∧ M.a v ≤ lam) (hε0 : 0 ≤ M.ε) (hε1 : M.ε ≤ 1) (k : ℕ) (v : V) :
    M.actK k v ≤ lam := by
  unfold SCClock.ClockData.actK
  split_ifs
  · have hpow : (1 - M.ε) ^ k ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    calc M.a v * (1 - M.ε) ^ k ≤ M.a v * 1 := mul_le_mul_of_nonneg_left hpow (ha v).1
      _ = M.a v := mul_one _
      _ ≤ lam := (ha v).2
  · exact (ha v).2

/-- Frozen node `rate_lb` (`SCClkHardNodes.lean:90`, `proof/clocks.md:491`). -/
theorem rate_lb {d : ℕ} (hd : 2 ≤ d) : RateLBStmt d := by
  refine ⟨lamc d * Real.exp (-1) / ((1 + lamc d) ^ (d + 1) + lamc d), ?_, ?_⟩
  · have hlam := lamc_pos hd
    positivity
  · intro V _ _ P l u hu ε hε0 hε1 k hk A hA y hyB
    obtain ⟨i, hi, hyBi⟩ := L.mem_hardB.mp hyB
    set M := hardExp P l u ε
    set Bi := SCClkRows.nbH P l i
    set Mi := M.restrictB Bi
    have hu_cube : u ∈ cube (SCForest.exX P l) := L.cube_of_isHardLabel hu
    have hM : M.Valid := L.hardExp_valid hd P l hu_cube hε0 hε1.le
    have hMi : Mi.Valid := SCClock.ClockData.restrictB_valid hM Bi
    have hA_ind : A ∈ indepSets M.G M.S := hA.1
    have hAi_ind : A ∩ Bi ∈ indepSets Mi.G Mi.S := by
      have hA' := SCClock.mem_indepSets.mp hA_ind
      exact SCClock.mem_indepSets.mpr ⟨inter_subset_left.trans hA'.1,
        fun x hx z hz => hA'.2 x (mem_inter.mp hx).1 z (mem_inter.mp hz).1⟩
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
        unfold SCClock.ClockData.actK
        simp [M, hyB]
      refine ⟨?_, ?_⟩
      · rw [rate_lb_postMean_pos_iff hM hA_ind k hyA,
          rate_lb_postMean_pos_iff hMi hAi_ind k hyAi,
          rate_lb_avail_iff P l u ε hA.2 hi hyBi, hact_eq]
      · intro hpos
        obtain ⟨hyav, hact_pos⟩ := (rate_lb_postMean_pos_iff hM hA_ind k hyA).mp hpos
        have hyav_i : y ∈ Mi.avail (A ∩ Bi) :=
          (rate_lb_avail_iff P l u ε hA.2 hi hyBi).mp hyav
        have hlab : labAct P l u y = lamc d := by
          rcases L.labAct_hard hu y with h | h
          · exact h
          · rw [hact_val, h, zero_mul] at hact_pos
            exact absurd hact_pos (lt_irrefl 0)
        have hact_lb : lamc d * Real.exp (-1) ≤ M.actK k y := by
          rw [hact_val, hlab]
          exact mul_le_mul_of_nonneg_left hk (lamc_pos hd).le
        have hKpos : (0 : ℝ) < (1 + lamc d) ^ (d + 1) + lamc d := by
          have := lamc_pos hd
          positivity
        have hM_le : ∀ v, M.actK k v ≤ lamc d :=
          rate_lb_actK_le (L.labAct_nonneg_le hd hu_cube) hε0 hε1.le k
        have hMi_le : ∀ v, Mi.actK k v ≤ lamc d :=
          rate_lb_actK_le (L.labAct_nonneg_le hd hu_cube) hε0 hε1.le k
        constructor
        · rw [rate_lb_postMean_eq_hcOcc hM hA_ind k hyA]
          refine le_trans (div_le_div_of_nonneg_right hact_lb hKpos.le) ?_
          exact SCClkRows.NP.rd_occ_lower P.GS P.GS_degree_le
            (SCClock.ClockData.actK_nonneg hM k) hM_le hyav
        · rw [rate_lb_postMean_eq_hcOcc hMi hAi_ind k hyAi]
          refine le_trans (div_le_div_of_nonneg_right (hact_eq ▸ hact_lb) hKpos.le) ?_
          exact SCClkRows.NP.rd_occ_lower P.GS P.GS_degree_le
            (SCClock.ClockData.actK_nonneg hMi k) hMi_le hyav_i

end N

/-- Frozen node `rate_lb` in the skeleton namespace (`SCClkHardNodes.lean:90`). -/
theorem rate_lb_proof {d : ℕ} (hd : 2 ≤ d) : RateLBStmt d :=
  N.rate_lb hd

end SCClkHard
end CritFPTAS
