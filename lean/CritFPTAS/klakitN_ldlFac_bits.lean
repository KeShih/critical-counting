import CritFPTAS.klakitDefsLA

/-!
# klakit node `ldlFac_bits` (v1 sub-node FAC of `ldlInv_bits`)

Frozen statement: `KLANodes.lean:89` (`CritFPTAS.KLA.ldlFac_bits`); design report
`formalization/reports/KLA-design.md` §12.5–§12.6 (row 5) and the prover log §12.10.
`may_assume`: none.

Source: "`ldlQ_bits` (Bareiss)", COMPUTABLE-SIMPLIFIED §3 Step 2: if every level entry has
`sizeQ ≤ σ`, every entry of the returned factors has `sizeQ ≤ 2σ + 2` (an entry of `L` is `1`, `0`
or a multiplier `S(i+1)0/S00` of a level, an entry of `D` is a pivot or `0`; `sizeQ_div_le`).

## Proof

Induction on `n` with the case split of `ldlQ_sound_aux` (`klakitDefsLA`): a negative leading
entry or a nonzero leading row (`find? = some`) returns `.neg`, impossible; on a zero leading row
the factors are `consL 0 L'`, `Fin.cons 0 D'` with `(L', D')` the factors of `S[1:,1:]`; on a
positive pivot they are `consL (S(i+1)0/S00) L'`, `Fin.cons (S 0 0) D'` with `(L', D')` the
factors of `schur S`.  Entries are read with `consL_zero_zero`, `consL_zero_succ`,
`consL_succ_zero`, `consL_succ_succ` and `Fin.cases`; `sizeQ 1 = 2`, `sizeQ 0 = 1`; a multiplier
has `sizeQ ≤ σ + σ` by `sizeQ_div_le`; a pivot has `sizeQ ≤ σ`.  Reused (exact names):
`CritFPTAS.KLA.{ldlQ, consL, LDLLev, consL_zero_zero, consL_zero_succ, consL_succ_zero,
consL_succ_succ}`, `CriticalCounting.Ising.Cost.{sizeQ, sizeQ_zero, sizeQ_one, sizeQ_div_le}`,
`CriticalCounting.Walks.Solve.schur`.
-/

namespace CritFPTAS.KLA.N

open Matrix Finset
open CriticalCounting.Ising.Cost
open CriticalCounting.Walks.Solve (schur qf_cons qf_schur schur_posDef)

/-- **[PROVED] (v1, sub-node FAC of `ldlInv_bits`) The factors** (source: "`ldlQ_bits`
(Bareiss)"): if every level entry has `sizeQ ≤ σ`, every entry of the returned factors has
`sizeQ ≤ 2σ + 2` (an entry of `L` is `1`, `0` or a multiplier `S(i+1)0/S00` of a level, an entry
of `D` is a pivot or `0`; `sizeQ_div_le`).  Statement verbatim from `KLANodes.lean`. -/
theorem ldlFac_bits : ∀ (n σ : ℕ) (S : Matrix (Fin n) (Fin n) ℚ) (L : Matrix (Fin n) (Fin n) ℚ)
    (D : Fin n → ℚ), LDLLev σ n S → ldlQ n S = .psd L D →
    (∀ i j, sizeQ (L i j) ≤ 2 * σ + 2) ∧ ∀ i, sizeQ (D i) ≤ 2 * σ + 2
  | 0, _, _, _, _, _, _ => ⟨fun i => i.elim0, fun i => i.elim0⟩
  | n + 1, σ, S, L, D, hlev, h => by
    obtain ⟨hent, hskip, hpiv⟩ := hlev
    have h1 : sizeQ (1 : ℚ) ≤ 2 * σ + 2 := by rw [sizeQ_one]; omega
    have h0 : sizeQ (0 : ℚ) ≤ 2 * σ + 2 := by rw [sizeQ_zero]; omega
    by_cases hneg : S 0 0 < 0
    · rw [ldlQ, if_pos hneg] at h; cases h
    by_cases hz : S 0 0 = 0
    · rw [ldlQ, if_neg hneg, if_pos hz] at h
      cases hf : (List.finRange n).find? (fun j => !decide (S 0 j.succ = 0)) with
      | some j => rw [hf] at h; cases h
      | none =>
        rw [hf] at h
        cases hr : ldlQ n (S.submatrix Fin.succ Fin.succ) with
        | neg x => rw [hr] at h; cases h
        | psd L' D' =>
          rw [hr] at h
          cases h
          obtain ⟨hL', hD'⟩ := ldlFac_bits n σ _ L' D' (hskip hz) hr
          refine ⟨fun i j => ?_, fun i => ?_⟩
          · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
            · rw [consL_zero_zero]; exact h1
            · rw [consL_zero_succ]; exact h0
            · rw [consL_succ_zero]; exact h0
            · rw [consL_succ_succ]; exact hL' i j
          · refine Fin.cases ?_ (fun i => ?_) i
            · rw [Fin.cons_zero]; exact h0
            · rw [Fin.cons_succ]; exact hD' i
    · have hp : 0 < S 0 0 := lt_of_le_of_ne (not_lt.1 hneg) (Ne.symm hz)
      rw [ldlQ, if_neg hneg, if_neg hz] at h
      cases hr : ldlQ n (schur S) with
      | neg x => rw [hr] at h; cases h
      | psd L' D' =>
        rw [hr] at h
        cases h
        obtain ⟨hL', hD'⟩ := ldlFac_bits n σ _ L' D' (hpiv hp) hr
        refine ⟨fun i j => ?_, fun i => ?_⟩
        · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
          · rw [consL_zero_zero]; exact h1
          · rw [consL_zero_succ]; exact h0
          · rw [consL_succ_zero]
            have := sizeQ_div_le (S i.succ 0) (S 0 0)
            have := hent i.succ 0
            have := hent 0 0
            omega
          · rw [consL_succ_succ]; exact hL' i j
        · refine Fin.cases ?_ (fun i => ?_) i
          · rw [Fin.cons_zero]; have := hent 0 0; omega
          · rw [Fin.cons_succ]; exact hD' i

/-- The node theorem under the name requested by the workflow task (`ldlFac_bits_proof`); the
same statement, verbatim. -/
theorem ldlFac_bits_proof : ∀ (n σ : ℕ) (S : Matrix (Fin n) (Fin n) ℚ)
    (L : Matrix (Fin n) (Fin n) ℚ)
    (D : Fin n → ℚ), LDLLev σ n S → ldlQ n S = .psd L D →
    (∀ i j, sizeQ (L i j) ≤ 2 * σ + 2) ∧ ∀ i, sizeQ (D i) ≤ 2 * σ + 2 :=
  ldlFac_bits

end CritFPTAS.KLA.N
