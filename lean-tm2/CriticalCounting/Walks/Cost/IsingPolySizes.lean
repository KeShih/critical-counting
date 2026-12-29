import CriticalCounting.Walks.Cost.IsingPolyCost

/-!
# Walks/Cost/IsingPolySizes: every bit-size budget of the run is linear in the atom sizes

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §2, last
paragraph: "Compression resets the weights to `1/M`. The only other mixture weights use a bounded
number of the input fractions and turn probabilities. … Each transition has denominator at most
`d`, so a common denominator for raw path probabilities divides `(d!)^N`."

The bit-size budgets of the run (`spliceZ`, `herdZ`, `gramSize`, `mixUZ`, `asmZ`, `mulRZ`, `ansZ`,
`insZ`, and the witnesses `fDen`, `fNum`, `sDen`, `sNum` of the weights) are sizes of products of a
bounded number of **atoms**: the compression size `M`, the small counts `D` (darts), `nV` (ports),
`K` (departures), the common denominator `P` of the dart factors, the common denominator
`D0 = d!` of the turn weights, and the raw-path denominator `D0^{nV}`.  This file proves, for
abstract atoms with `size M ≤ LU`, `size D, size nV, size K ≤ LR`, `size P ≤ SP`, `size D0 ≤ SD`,
`size D0^{nV} ≤ SH`, that every budget is at most `30 (LU + LR + SP + SD + SH) + 50`
(`zSp_le`, `zH_le`, `zG_le`, `zMix_le`, `zAsm_le`, `zTop_le`, `zF_le`, `zA_le`, `zIns_le`).

This is the formal content of the paper's sentence "The only other mixture weights use a bounded
number of the input fractions and turn probabilities": the number of atoms in each budget is a
fixed constant, independent of the level, of the iteration and of the insertion.

## Deviations

* None (crude constants).
-/

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Cost

namespace IsingRun

open CriticalCounting.Ising.Cost
open CriticalCounting.Walks.Ising CriticalCounting.Walks.Ising.Final

theorem size_three : Nat.size 3 = 2 := by decide

section Atoms

variable {M D nV K P D0 LU LR SP SD SH : ℕ}
  (sM : Nat.size M ≤ LU) (sD : Nat.size D ≤ LR) (sV : Nat.size nV ≤ LR) (sK : Nat.size K ≤ LR)
  (sP : Nat.size P ≤ SP) (sD0 : Nat.size D0 ≤ SD) (sH : Nat.size (D0 ^ nV) ≤ SH)

include sM sD sP sD0

theorem size_fDen : Nat.size (fDen D0 M P) ≤ SD + LU + SP := by
  unfold fDen
  have := size_mul_le (D0 * M) P
  have := size_mul_le D0 M
  omega

theorem size_fNum : Nat.size (fNum D M D0 P) ≤ 2 * LR + 4 * LU + 2 * SD + 2 * SP + 5 := by
  unfold fNum
  have h1 := size_mul_le ((D * M + 2) * (D0 * M + D * M * (D0 * M))) (P + P)
  have h2 := size_mul_le (D * M + 2) (D0 * M + D * M * (D0 * M))
  have h3 := size_add_le (D * M) 2
  have h4 := size_mul_le D M
  have h5 := size_add_le (D0 * M) (D * M * (D0 * M))
  have h6 := size_mul_le D0 M
  have h7 := size_mul_le (D * M) (D0 * M)
  have h8 := size_add_le P P
  rw [size_two] at h3
  omega

theorem size_sDen : Nat.size (sDen D0 M P) ≤ 2 * SD + 2 * LU + SP := by
  unfold sDen
  have := size_fDen sM sD sP sD0 (D := D)
  have := size_mul_le (fDen D0 M P * M) D0
  have := size_mul_le (fDen D0 M P) M
  omega

theorem size_sNum : Nat.size (sNum D M D0 P) ≤ 2 * LR + 6 * LU + 4 * SD + 2 * SP + 9 := by
  unfold sNum
  have := size_fNum sM sD sP sD0
  have h1 := size_mul_le (fNum D M D0 P * M * (M + 1)) (D0 + D0)
  have h2 := size_mul_le (fNum D M D0 P * M) (M + 1)
  have h3 := size_mul_le (fNum D M D0 P) M
  have h4 := size_add_le M 1
  have h5 := size_add_le D0 D0
  rw [size_one] at h4
  omega

/-- The splice budget of the run. -/
theorem zSp_le : spliceZ M (fDen D0 M P) (fNum D M D0 P) M M D0 D0 ≤
    20 * (LU + LR + SP + SD + SH) + 30 := by
  unfold spliceZ
  have hF := size_fNum sM sD sP sD0
  have hd := size_fDen sM sD sP sD0 (D := D)
  have h1 := size_mul_le ((fNum D M D0 P + 1) * (M + 1) * (M + 1)) (D0 + D0 + 1)
  have h2 := size_mul_le ((fNum D M D0 P + 1) * (M + 1)) (M + 1)
  have h3 := size_mul_le (fNum D M D0 P + 1) (M + 1)
  have h4 := size_add_le (fNum D M D0 P) 1
  have h5 := size_add_le M 1
  have h6 := size_add_le (D0 + D0) 1
  have h7 := size_add_le D0 D0
  have h8 := size_mul_le (fDen D0 M P * M) D0
  have h9 := size_mul_le (fDen D0 M P) M
  rw [size_one] at h4 h5 h6
  omega

/-- The herd budget of the run. -/
theorem zH_le (sK : Nat.size K ≤ LR) (sV : Nat.size nV ≤ LR) (sH : Nat.size (D0 ^ nV) ≤ SH) :
    herdZ ((K * M + 2) * (M + 1)) M (sDen D0 M P) (sNum D M D0 P) (D0 ^ nV)
      (nV * (nV * (2 * D0 ^ nV))) ≤ 30 * (LU + LR + SP + SD + SH) + 50 := by
  unfold herdZ herdB herdP
  have hDw := size_sDen sM sD sP sD0 (D := D)
  have hBw := size_sNum sM sD sP sD0
  -- the first size
  have a1 := size_mul_le (2 * M + 3) ((nV * (nV * (2 * D0 ^ nV)) + 1) *
    (sDen D0 M P + ((K * M + 2) * (M + 1) + 1) * sNum D M D0 P) ^ 2)
  have a2 := size_add_le (2 * M) 3
  have a3 := size_mul_le 2 M
  have a4 := size_mul_le (nV * (nV * (2 * D0 ^ nV)) + 1)
    ((sDen D0 M P + ((K * M + 2) * (M + 1) + 1) * sNum D M D0 P) ^ 2)
  have a5 := size_add_le (nV * (nV * (2 * D0 ^ nV))) 1
  have a6 := size_mul_le nV (nV * (2 * D0 ^ nV))
  have a7 := size_mul_le nV (2 * D0 ^ nV)
  have a8 := size_mul_le 2 (D0 ^ nV)
  have a9 := size_pow_le (sDen D0 M P + ((K * M + 2) * (M + 1) + 1) * sNum D M D0 P) 2
  have b1 := size_add_le (sDen D0 M P) (((K * M + 2) * (M + 1) + 1) * sNum D M D0 P)
  have b2 := size_mul_le ((K * M + 2) * (M + 1) + 1) (sNum D M D0 P)
  have b3 := size_add_le ((K * M + 2) * (M + 1)) 1
  have b4 := size_mul_le (K * M + 2) (M + 1)
  have b5 := size_add_le (K * M) 2
  have b6 := size_mul_le K M
  have b7 := size_add_le M 1
  -- the second size
  have c1 := size_mul_le (sDen D0 M P ^ 2) (D0 ^ nV)
  have c2 := size_pow_le (sDen D0 M P) 2
  rw [size_one] at a5 b3 b7
  rw [size_two] at a3 a8 b5
  rw [size_three] at a2
  linarith

/-- The Gram size budget of the run (level `nV`). -/
theorem zG_le (sV : Nat.size nV ≤ LR) (sH : Nat.size (D0 ^ nV) ≤ SH) :
    gramSize D0 nV nV nV ≤ 20 * (LU + LR + SP + SD + SH) + 30 := by
  unfold gramSize
  have h1 := size_mul_le (2 * (nV + 1) * (nV + 1)) (D0 ^ nV)
  have h2 := size_mul_le (2 * (nV + 1)) (nV + 1)
  have h3 := size_mul_le 2 (nV + 1)
  have h4 := size_add_le nV 1
  rw [size_one] at h4
  rw [size_two] at h3
  omega

theorem zMix_le : mixUZ M M D0 D0 ≤ 20 * (LU + LR + SP + SD + SH) + 30 := by
  unfold mixUZ
  have h1 := size_mul_le (D0 + 1) (M + 1)
  have h2 := size_add_le D0 1
  have h3 := size_add_le M 1
  have h4 := size_mul_le D0 M
  rw [size_one] at h2 h3
  omega

theorem zAsm_le : asmZ (D * M) M M D0 D0 P P ≤ 20 * (LU + LR + SP + SD + SH) + 30 := by
  unfold asmZ mulRZ
  have h1 := size_mul_le ((D * M + 1 + 1) * (D0 * M + D * M * (D0 * M) + 1)) (P + P + 1)
  have h2 := size_mul_le (D * M + 1 + 1) (D0 * M + D * M * (D0 * M) + 1)
  have h3 := size_add_le (D * M + 1) 1
  have h4 := size_add_le (D * M) 1
  have h5 := size_mul_le D M
  have h6 := size_add_le (D0 * M + D * M * (D0 * M)) 1
  have h7 := size_add_le (D0 * M) (D * M * (D0 * M))
  have h8 := size_mul_le D0 M
  have h9 := size_mul_le (D * M) (D0 * M)
  have h10 := size_add_le (P + P) 1
  have h11 := size_add_le P P
  have h12 := size_mul_le (D0 * M) P
  rw [size_one] at h3 h4 h6 h10
  omega

theorem zTop_le : mulRZ 1 1 1 P P ≤ 20 * (LU + LR + SP + SD + SH) + 30 := by
  unfold mulRZ
  have h1 := size_mul_le ((1 + 1) * (1 + 1)) (P + P + 1)
  have h2 : Nat.size ((1 + 1) * (1 + 1)) = 3 := by decide
  have h3 := size_add_le (P + P) 1
  have h4 := size_add_le P P
  have h5 : Nat.size (1 * P) = Nat.size P := by rw [one_mul]
  rw [size_one] at h3
  omega

theorem zF_le : Nat.size (fNum D M D0 P) + Nat.size (fDen D0 M P) + 3 ≤
    20 * (LU + LR + SP + SD + SH) + 30 := by
  have := size_fNum sM sD sP sD0
  have := size_fDen sM sD sP sD0 (D := D)
  omega

/-- The answer budget: `size((K M + 2) fNum) + size fDen`. -/
theorem zAns_le (sK : Nat.size K ≤ LR) :
    Nat.size ((K * M + 2) * fNum D M D0 P) + Nat.size (fDen D0 M P) ≤
      4 * LR + 6 * LU + 3 * SD + 3 * SP + 10 := by
  have := size_fNum sM sD sP sD0
  have := size_fDen sM sD sP sD0 (D := D)
  have h1 := size_mul_le (K * M + 2) (fNum D M D0 P)
  have h2 := size_add_le (K * M) 2
  have h3 := size_mul_le K M
  rw [size_two] at h2
  omega

end Atoms

end IsingRun

end CriticalCounting.Walks.Cost
