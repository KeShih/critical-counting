import CritFPTAS.klakitDefsLA

/-!
# klakit node `gramDefect_bits` (entries of `1 − AᵀA` have polynomial size)

Frozen statement: `KLANodes.lean:187` (`CritFPTAS.KLA.gramDefect_bits`, v1 shared helper of
`contrCertOfLDL_bits` and `contrCertOfLDLM_time_le`); design report
`formalization/reports/KLA-design.md` §12.5–§12.6.  `may_assume`: none.

Source: learner.md Lemma 10 "The bit lengths are polynomial by Bareiss/Hadamard"; the skeleton's
plan "by clearing the denominators of the two columns (old `OnGrid.mul`, `OnGrid.list_sum`)".

## Proof

An entry of `gramDefect A` is `c − Σ_k A k i · A k j` with `c ∈ {0, 1}` (definitional form of
`KLADefs.gramDefect`).  Each product has `sizeQ ≤ 2s` (`sizeQ_mul_le`); the sum of the `r`
products is bounded by clearing denominators, i.e. the old `sizeQ_list_sum_le`
(`Walks/Cost/HCLevelBase.lean`, which is `OnGrid.list_sum` on the grid of the product of the
denominators followed by `OnGrid.sizeQ_le`), giving `sumSz r (2s) = 4rs + 2s + size r + 4`; the
subtraction from `c` costs `sizeQ_sub_le`.  The resulting `8rs + 4s + 2·size r + 13` is at most
`8(r+s+2)² ≤ (r+s+2)⁵`.

Reuse (exact names): `CriticalCounting.Ising.Cost.sizeQ_mul_le`, `sizeQ_sub_le`, `sizeQ_one`,
`sizeQ_zero`, `size_le_self`;
`CriticalCounting.Walks.Cost.sizeQ_list_sum_le`, `sumSz`; Mathlib `List.sum_ofFn`,
`List.length_ofFn`, `List.mem_ofFn'`.
-/

namespace CritFPTAS.KLA.N

open Matrix Finset
open CriticalCounting.Ising.Cost
open CriticalCounting.Walks.Solve (schur qf_cons qf_schur schur_posDef)

/-- The sum `Σ_k A k i · A k j` has size `≤ sumSz r (2s)`. -/
private theorem gramDefect_bits_sum {r s : ℕ} (A : Matrix (Fin r) (Fin r) ℚ)
    (hA : ∀ i j, sizeQ (A i j) ≤ s) (i j : Fin r) :
    sizeQ (∑ k, A k i * A k j) ≤ CriticalCounting.Walks.Cost.sumSz r (2 * s) := by
  rw [← List.sum_ofFn]
  refine CriticalCounting.Walks.Cost.sizeQ_list_sum_le _ (fun x hx => ?_) (by simp)
  obtain ⟨k, rfl⟩ := (List.mem_ofFn' _ x).mp hx
  show sizeQ (A k i * A k j) ≤ 2 * s
  have := sizeQ_mul_le (A k i) (A k j)
  have := hA k i
  have := hA k j
  omega

/-- **[PROVED]** Entries of `1 − AᵀA` have polynomial size (frozen statement verbatim). -/
theorem gramDefect_bits :
    ∃ C : ℕ, ∀ (r s : ℕ) (A : Matrix (Fin r) (Fin r) ℚ), (∀ i j, sizeQ (A i j) ≤ s) →
      ∀ i j, sizeQ (gramDefect A i j) ≤ (r + s + 2) ^ C := by
  refine ⟨5, fun r s A hA i j => ?_⟩
  have hsum := gramDefect_bits_sum A hA i j
  have hsr := size_le_self r
  unfold CriticalCounting.Walks.Cost.sumSz at hsum
  -- the entry has size `≤ 8rs + 4s + 2 size r + 13`
  have hent : sizeQ (gramDefect A i j) ≤ 8 * (r * s) + 4 * s + 2 * r + 13 := by
    have hrs : 2 * (r * (2 * s)) = 4 * (r * s) := by ring
    unfold gramDefect
    split_ifs
    · have := sizeQ_sub_le 1 (∑ k, A k i * A k j)
      rw [sizeQ_one] at this
      omega
    · have := sizeQ_sub_le 0 (∑ k, A k i * A k j)
      rw [sizeQ_zero] at this
      omega
  refine hent.trans ?_
  -- `8rs + 4s + 2r + 13 ≤ 8 N² ≤ N⁵` with `N = r + s + 2 ≥ 2`
  set N := r + s + 2 with hN
  have h2 : 2 ≤ N := by omega
  have h8 : 8 ≤ N ^ 3 := by
    calc 8 = 2 ^ 3 := by norm_num
      _ ≤ N ^ 3 := Nat.pow_le_pow_left h2 3
  have hsq : 8 * (r * s) + 4 * s + 2 * r + 13 ≤ 8 * N ^ 2 := by
    rw [hN]; ring_nf; nlinarith
  calc 8 * (r * s) + 4 * s + 2 * r + 13 ≤ 8 * N ^ 2 := hsq
    _ ≤ N ^ 3 * N ^ 2 := Nat.mul_le_mul_right _ h8
    _ = N ^ 5 := by ring

/-- **[PROVED]** The node under the prover-task name (same statement, verbatim). -/
theorem gramDefect_bits_proof :
    ∃ C : ℕ, ∀ (r s : ℕ) (A : Matrix (Fin r) (Fin r) ℚ), (∀ i j, sizeQ (A i j) ≤ s) →
      ∀ i j, sizeQ (gramDefect A i j) ≤ (r + s + 2) ^ C :=
  gramDefect_bits

end CritFPTAS.KLA.N
