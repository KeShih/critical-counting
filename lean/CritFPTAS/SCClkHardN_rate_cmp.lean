import CritFPTAS.SCClkHardLib

/-!
# CLOCKS-HARD node `rate_cmp` (proof; obligation `scclkhard`)

Proves `SCClkHard.RateCmpStmt d` (`SCClkHardDefs.lean:341`, `SCClkHardNodes.lean:95`,
`proof/clocks.md:493`), providing `N.rate_cmp` and `rate_cmp_proof`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkHard
namespace N

open Finset SCScores

/-- Pointwise decomposition of occupation into pattern indicators on `B'` (`proof/clocks.md:493`). -/
theorem rate_cmp_occ_eq_sum_patInd {V : Type*} [DecidableEq V] (B' I : Finset V) {y : V}
    (hy : y ∈ B') :
    SCClock.occ y I = ∑ ρ ∈ B'.powerset, if y ∈ ρ then patInd B' ρ I else 0 := by
  rw [Finset.sum_eq_single (I ∩ B')]
  · unfold patInd SCClock.occ
    simp [Finset.mem_inter, hy]
  · intro ρ _ hne
    unfold patInd
    rw [if_neg (Ne.symm hne), ite_self]
  · intro h
    exact absurd (Finset.mem_powerset.mpr Finset.inter_subset_right) h

/-- Posterior occupancy equals the sum of pattern posteriors containing `y` (`proof/clocks.md:493`). -/
theorem rate_cmp_postMean_eq_sum_pat {V : Type*} [DecidableEq V] (M : SCClock.ClockData V)
    (B' A' : Finset V) (k : ℕ) {y : V} (hy : y ∈ B') :
    M.postMean A' k y = ∑ ρ ∈ B'.powerset, if y ∈ ρ then M.postE A' k (patInd B' ρ) else 0 := by
  unfold SCClock.ClockData.postMean SCClock.ClockData.postE
  calc ∑ I ∈ indepSets M.G M.S, M.postLaw A' k I * SCClock.occ y I
      = ∑ I ∈ indepSets M.G M.S,
          ∑ ρ ∈ B'.powerset, if y ∈ ρ then M.postLaw A' k I * patInd B' ρ I else 0 := by
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [rate_cmp_occ_eq_sum_patInd B' I hy, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ρ _ => ?_
        split_ifs <;> ring
    _ = ∑ ρ ∈ B'.powerset,
          ∑ I ∈ indepSets M.G M.S, if y ∈ ρ then M.postLaw A' k I * patInd B' ρ I else 0 :=
        Finset.sum_comm
    _ = ∑ ρ ∈ B'.powerset, if y ∈ ρ then
          ∑ I ∈ indepSets M.G M.S, M.postLaw A' k I * patInd B' ρ I else 0 := by
        refine Finset.sum_congr rfl fun ρ _ => ?_
        by_cases hyρ : y ∈ ρ <;> simp [hyρ]

/-- Difference of full and block rates at `y ∈ B_i` as a sum of pattern deviations (`proof/clocks.md:493`). -/
theorem rate_cmp_diff_eq_sum_devP {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) (M : SCClock.ClockData V) (A : Finset V) (k : ℕ)
    {i y : V} (hi : i ∈ sepRoots P l) (hy : y ∈ SCClkRows.nbH P l i) (hyA : y ∉ A) :
    rateJ M A k y - rateB M (sepRoots P l) (SCClkRows.nbH P l) A k y =
      ∑ ρ ∈ (SCClkRows.nbH P l i).powerset,
        if y ∈ ρ then devP M (SCClkRows.nbH P l) A k i ρ else 0 := by
  rw [L.rateB_eq M hi hy A k]
  unfold rateJ
  rw [if_neg hyA, if_pos hyA]
  rw [rate_cmp_postMean_eq_sum_pat M (SCClkRows.nbH P l i) A k hy,
    rate_cmp_postMean_eq_sum_pat (M.restrictB (SCClkRows.nbH P l i)) (SCClkRows.nbH P l i)
      (A ∩ SCClkRows.nbH P l i) k hy,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  unfold devP patM patMb
  split_ifs <;> ring

/-- Per-site squared rate difference bound via Cauchy-Schwarz (`proof/clocks.md:493`). -/
theorem rate_cmp_site_sq_le {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) (M : SCClock.ClockData V) (A : Finset V) (k : ℕ)
    {i y : V} (hi : i ∈ sepRoots P l) (hy : y ∈ SCClkRows.nbH P l i) :
    (rateJ M A k y - rateB M (sepRoots P l) (SCClkRows.nbH P l) A k y) ^ 2 ≤
      (2 : ℝ) ^ (d + 2) *
        ∑ ρ ∈ (SCClkRows.nbH P l i).powerset, devP M (SCClkRows.nbH P l) A k i ρ ^ 2 := by
  set Bi := SCClkRows.nbH P l i
  have hsum_nonneg :
      0 ≤ ∑ ρ ∈ Bi.powerset, devP M (SCClkRows.nbH P l) A k i ρ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hyA : y ∈ A
  · rw [L.rateB_eq M hi hy A k]
    unfold rateJ
    simp only [hyA, if_true, not_true_eq_false, if_false, sub_self, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow]
    positivity
  · rw [rate_cmp_diff_eq_sum_devP P l M A k hi hy hyA]
    have hcs := sq_sum_le_card_mul_sum_sq (s := Bi.powerset)
      (f := fun ρ => if y ∈ ρ then devP M (SCClkRows.nbH P l) A k i ρ else 0)
    have hsq : ∑ ρ ∈ Bi.powerset,
        (if y ∈ ρ then devP M (SCClkRows.nbH P l) A k i ρ else 0) ^ 2 ≤
        ∑ ρ ∈ Bi.powerset, devP M (SCClkRows.nbH P l) A k i ρ ^ 2 := by
      refine Finset.sum_le_sum fun ρ _ => ?_
      split_ifs
      · exact le_rfl
      · simpa using sq_nonneg (devP M (SCClkRows.nbH P l) A k i ρ)
    have hcard : ((Bi.powerset.card : ℕ) : ℝ) ≤ (2 : ℝ) ^ (d + 2) := by
      rw [Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]
      exact pow_le_pow_right₀ (by norm_num) (L.card_nbH_le P l i)
    calc (∑ ρ ∈ Bi.powerset, if y ∈ ρ then devP M (SCClkRows.nbH P l) A k i ρ else 0) ^ 2
        ≤ (Bi.powerset.card : ℝ) *
            ∑ ρ ∈ Bi.powerset, (if y ∈ ρ then devP M (SCClkRows.nbH P l) A k i ρ else 0) ^ 2 :=
          hcs
      _ ≤ (2 : ℝ) ^ (d + 2) *
            ∑ ρ ∈ Bi.powerset, devP M (SCClkRows.nbH P l) A k i ρ ^ 2 :=
          mul_le_mul hcard hsq (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

/-- Frozen node `rate_cmp` (`SCClkHardNodes.lean:95`, `proof/clocks.md:493`). -/
theorem rate_cmp {d : ℕ} (hd : 2 ≤ d) : RateCmpStmt d := by
  refine ⟨((d + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (d + 2), by positivity, ?_⟩
  intro V _ _ P l u ε k A
  set M := hardExp P l u ε
  unfold hardB sDev
  rw [Finset.sum_biUnion (L.pairwiseDisjoint_nbH P l), Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  set Bi := SCClkRows.nbH P l i
  have hsum_nonneg :
      0 ≤ ∑ ρ ∈ Bi.powerset, devP M (SCClkRows.nbH P l) A k i ρ ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hBi : (Bi.card : ℝ) ≤ ((d + 2 : ℕ) : ℝ) := by
    exact_mod_cast L.card_nbH_le P l i
  calc ∑ y ∈ Bi, (rateJ M A k y - rateB M (sepRoots P l) (SCClkRows.nbH P l) A k y) ^ 2
      ≤ ∑ _y ∈ Bi, (2 : ℝ) ^ (d + 2) *
          ∑ ρ ∈ Bi.powerset, devP M (SCClkRows.nbH P l) A k i ρ ^ 2 :=
        Finset.sum_le_sum fun y hy => rate_cmp_site_sq_le P l M A k hi hy
    _ = (Bi.card : ℝ) * ((2 : ℝ) ^ (d + 2) *
          ∑ ρ ∈ Bi.powerset, devP M (SCClkRows.nbH P l) A k i ρ ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((d + 2 : ℕ) : ℝ) * ((2 : ℝ) ^ (d + 2) *
          ∑ ρ ∈ Bi.powerset, devP M (SCClkRows.nbH P l) A k i ρ ^ 2) :=
        mul_le_mul_of_nonneg_right hBi (by positivity)
    _ = ((d + 2 : ℕ) : ℝ) * (2 : ℝ) ^ (d + 2) *
          ∑ ρ ∈ Bi.powerset, devP M (SCClkRows.nbH P l) A k i ρ ^ 2 := by
        ring

end N

/-- Frozen node `rate_cmp` in the skeleton namespace (`SCClkHardNodes.lean:95`). -/
theorem rate_cmp_proof {d : ℕ} (hd : 2 ≤ d) : RateCmpStmt d :=
  N.rate_cmp hd

end SCClkHard
end CritFPTAS
