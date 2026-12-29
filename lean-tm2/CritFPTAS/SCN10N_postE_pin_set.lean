import CritFPTAS.SCN10Defs

/-!
# SCN10 node proof: `postE_pin_set`

Proves the frozen node `SCN10Nodes.postE_pin_set` (`formalization/lean/CritFPTAS/SCN10Nodes.lean:440`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCN10

open Finset CritFPTAS.SCClock

section Clock

variable {V : Type*} [DecidableEq V] {M : ClockData V}

private lemma setInd_insert (z : V) (N I : Finset V) :
    setInd (insert z N) I = occ z I * setInd N I := by
  by_cases hz : z ∈ I <;> by_cases hN : N ⊆ I <;> simp [setInd, occ, insert_subset_iff, hz, hN]

/-- `SCN10Nodes.lean:440`: iterated posterior pinning over a disjoint set `N`. -/
theorem postE_pin_set_proof (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S) (k : ℕ)
    {N : Finset V} (hNA : Disjoint N A) (g : Finset V → ℝ) :
    M.postE A k (fun I => setInd N I * g I) = M.postE A k (setInd N) * M.postE (A ∪ N) k g := by
  induction N using Finset.induction_on generalizing A with
  | empty =>
    have h1 : M.postE A k (setInd ∅) = 1 := by
      unfold ClockData.postE setInd
      simpa using ClockData.sum_postLaw hM hA k
    simp [h1, setInd]
  | @insert z N hzN ih =>
    have hzA : z ∉ A := (Finset.disjoint_insert_left.mp hNA).1
    have hNA' : Disjoint N A := (Finset.disjoint_insert_left.mp hNA).2
    have hmul : (fun I => setInd (insert z N) I * g I) =
        fun I => occ z I * (setInd N I * g I) := by
      funext I
      rw [setInd_insert, mul_assoc]
    have hind : setInd (insert z N) = fun I => occ z I * setInd N I := by
      funext I
      exact setInd_insert z N I
    rw [hmul, ClockData.postE_pin hM hA k hzA (fun I => setInd N I * g I)]
    rw [hind, ClockData.postE_pin hM hA k hzA (setInd N)]
    by_cases hzav : z ∈ M.avail A
    · have hA' : insert z A ∈ indepSets M.G M.S := ClockData.insert_mem_indep hA hzav
      have hN' : Disjoint N (insert z A) := Finset.disjoint_insert_right.mpr ⟨hzN, hNA'⟩
      rw [ih hA' hN', insert_union, union_insert, mul_assoc]
    · have hm0 : M.postMean A k z = 0 := by
        rcases (ClockData.postMean_mem_Icc hM hA k z).1.eq_or_lt with h0 | hpos
        · exact h0.symm
        · exact absurd (ClockData.mem_avail_of_postMean_pos hM k hzA hpos) hzav
      simp [hm0]

end Clock

end CritFPTAS.SCN10
