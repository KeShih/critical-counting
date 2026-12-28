import CritFPTAS.SCClkHardLib
import CritFPTAS.SCClockEst

/-!
# CLOCKS-HARD node `c38_bar` (proof; obligation `scclkhard`)

Proves `SCClkHard.C38BarStmt d` (`SCClkHardDefs.lean:350`, `SCClkHardNodes.lean:101`,
`proof/clocks.md:494`), providing `N.c38_bar` and `c38_bar_proof`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkHard
namespace N

open Finset SCScores

/-- Posterior probability of a pattern indicator lies in `[0, 1]` (`SCClock.lean:288`). -/
theorem c38_bar_postE_patInd_mem_Icc {V : Type*} [DecidableEq V] {M : SCClock.ClockData V}
    (hM : M.Valid) {A' : Finset V} (hA' : A' ∈ indepSets M.G M.S) (k : ℕ) (B' ρ : Finset V) :
    0 ≤ M.postE A' k (patInd B' ρ) ∧ M.postE A' k (patInd B' ρ) ≤ 1 := by
  have h1 := SCClock.ClockData.sum_postLaw hM hA' k
  unfold SCClock.ClockData.postE
  constructor
  · refine Finset.sum_nonneg fun I _ =>
      mul_nonneg (SCClock.ClockData.postLaw_nonneg hM A' k I) ?_
    unfold patInd
    split_ifs <;> norm_num
  · calc ∑ I ∈ indepSets M.G M.S, M.postLaw A' k I * patInd B' ρ I
        ≤ ∑ I ∈ indepSets M.G M.S, M.postLaw A' k I := Finset.sum_le_sum fun I _ => by
          have hnn := SCClock.ClockData.postLaw_nonneg hM A' k I
          unfold patInd
          split_ifs <;> linarith
      _ = 1 := h1

/-- Every entry of the block jump matrix `J̄` has modulus at most `1` (`proof/clocks.md:494`). -/
theorem c38_bar_abs_jumpB_le_one {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ} (hd : 2 ≤ d)
    (P : DirectedProblem V d) (l : List V) {u : V → ℝ} (hu : u ∈ cube (SCForest.exX P l))
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (k : ℕ) {A : Finset V} (hA : IsReach P l A)
    {i : V} (hi : i ∈ sepRoots P l) (ρ : Finset V) (y : V) :
    |jumpB (hardExp P l u ε) (sepRoots P l) (SCClkRows.nbH P l) A k i ρ y| ≤ 1 := by
  set M := hardExp P l u ε
  set Bi := SCClkRows.nbH P l i
  set Mi := M.restrictB Bi
  unfold jumpB
  split_ifs with h
  · rcases h with ⟨hyBi, hrate⟩
    have hM : M.Valid := L.hardExp_valid hd P l hu hε0 hε1
    have hMi : Mi.Valid := SCClock.ClockData.restrictB_valid hM Bi
    have hAi : A ∩ Bi ∈ indepSets Mi.G Mi.S := by
      have hA' := SCClock.mem_indepSets.mp hA.1
      exact SCClock.mem_indepSets.mpr ⟨Finset.inter_subset_left.trans hA'.1,
        fun x hx z hz => hA'.2 x (Finset.mem_inter.mp hx).1 z (Finset.mem_inter.mp hz).1⟩
    rw [L.rateB_eq M hi hyBi A k] at hrate
    have hyA : y ∉ A := by
      intro hyA
      simp [hyA] at hrate
    have hpos : 0 < Mi.postMean (A ∩ Bi) k y := by
      simpa [hyA] using hrate
    have hyAi : y ∉ A ∩ Bi := fun hmem => hyA (Finset.mem_inter.mp hmem).1
    have hyav : y ∈ Mi.avail (A ∩ Bi) :=
      SCClock.ClockData.mem_avail_of_postMean_pos hMi k hyAi hpos
    have hAi_ins : insert y A ∩ Bi ∈ indepSets Mi.G Mi.S := by
      rw [Finset.insert_inter_of_mem hyBi]
      exact SCClock.ClockData.insert_mem_indep hAi hyav
    have h1 := c38_bar_postE_patInd_mem_Icc hMi hAi_ins k Bi ρ
    have h2 := c38_bar_postE_patInd_mem_Icc hMi hAi k Bi ρ
    change |Mi.postE (insert y A ∩ Bi) k (patInd Bi ρ) - Mi.postE (A ∩ Bi) k (patInd Bi ρ)| ≤ 1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · simp

/-- Frozen node `c38_bar` (`SCClkHardNodes.lean:101`, `proof/clocks.md:494`). -/
theorem c38_bar {d : ℕ} (hd : 2 ≤ d) : C38BarStmt d := by
  refine ⟨(2 : ℝ) ^ (d + 2), by positivity, ?_⟩
  intro V _ _ P l u hu ε hε0 hε1 k A hA
  set M := hardExp P l u ε
  constructor
  · intro i hi ρ _
    set Bi := SCClkRows.nbH P l i
    have hsub : ∑ y ∈ hardB P l, |jumpB M (sepRoots P l) (SCClkRows.nbH P l) A k i ρ y| =
        ∑ y ∈ Bi, |jumpB M (sepRoots P l) (SCClkRows.nbH P l) A k i ρ y| := by
      symm
      refine Finset.sum_subset (L.nbH_subset_hardB hi) fun y _ hy => ?_
      unfold jumpB
      have hny : y ∉ SCClkRows.nbH P l i := hy
      simp [hny]
    calc ∑ y ∈ hardB P l, |jumpB M (sepRoots P l) (SCClkRows.nbH P l) A k i ρ y|
        = ∑ y ∈ Bi, |jumpB M (sepRoots P l) (SCClkRows.nbH P l) A k i ρ y| := hsub
      _ ≤ ∑ _y ∈ Bi, (1 : ℝ) :=
          Finset.sum_le_sum fun y _ => c38_bar_abs_jumpB_le_one hd P l hu hε0 hε1 k hA hi ρ y
      _ = (Bi.card : ℝ) := by simp
      _ ≤ ((d + 2 : ℕ) : ℝ) := by exact_mod_cast L.card_nbH_le P l i
      _ ≤ (2 : ℝ) ^ (d + 2) := by exact_mod_cast (Nat.lt_two_pow_self (n := d + 2)).le
  · intro y hyB
    obtain ⟨i₀, hi₀, hyi₀⟩ := L.mem_hardB.mp hyB
    have hcol : ∑ i ∈ sepRoots P l, ∑ ρ ∈ (SCClkRows.nbH P l i).powerset,
          |jumpB M (sepRoots P l) (SCClkRows.nbH P l) A k i ρ y| =
        ∑ ρ ∈ (SCClkRows.nbH P l i₀).powerset,
          |jumpB M (sepRoots P l) (SCClkRows.nbH P l) A k i₀ ρ y| := by
      rw [Finset.sum_eq_single i₀]
      · intro i hi hne
        refine Finset.sum_eq_zero fun ρ _ => ?_
        have hny : y ∉ SCClkRows.nbH P l i := fun hyi => hne (L.block_unique hi hi₀ hyi hyi₀)
        unfold jumpB
        simp [hny]
      · intro h
        exact absurd hi₀ h
    calc ∑ i ∈ sepRoots P l, ∑ ρ ∈ (SCClkRows.nbH P l i).powerset,
            |jumpB M (sepRoots P l) (SCClkRows.nbH P l) A k i ρ y|
        = ∑ ρ ∈ (SCClkRows.nbH P l i₀).powerset,
            |jumpB M (sepRoots P l) (SCClkRows.nbH P l) A k i₀ ρ y| := hcol
      _ ≤ ∑ _ρ ∈ (SCClkRows.nbH P l i₀).powerset, (1 : ℝ) :=
          Finset.sum_le_sum fun ρ _ => c38_bar_abs_jumpB_le_one hd P l hu hε0 hε1 k hA hi₀ ρ y
      _ = ((SCClkRows.nbH P l i₀).powerset.card : ℝ) := by simp
      _ = (2 : ℝ) ^ (SCClkRows.nbH P l i₀).card := by
          rw [Finset.card_powerset, Nat.cast_pow, Nat.cast_ofNat]
      _ ≤ (2 : ℝ) ^ (d + 2) := pow_le_pow_right₀ (by norm_num) (L.card_nbH_le P l i₀)

end N

/-- Frozen node `c38_bar` in the skeleton namespace (`SCClkHardNodes.lean:101`). -/
theorem c38_bar_proof {d : ℕ} (hd : 2 ≤ d) : C38BarStmt d :=
  N.c38_bar hd

end SCClkHard
end CritFPTAS
