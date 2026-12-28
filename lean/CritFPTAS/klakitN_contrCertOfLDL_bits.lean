import CritFPTAS.klakitDefsLA

/-!
# klakit node `contrCertOfLDL_bits` (bits of the contraction certificate)

Frozen statement: `KLANodes.lean:195` (`CritFPTAS.KLA.contrCertOfLDL_bits`); design report
`formalization/reports/KLA-design.md` §12.5–§12.6 (node 17).  Node-file convention (§12.5):
namespace `CritFPTAS.KLA.N`, main theorem `contrCertOfLDL_bits` with the frozen statement verbatim,
preceded by one explicit hypothesis per `may_assume` entry, whose type is that frozen statement
verbatim: `H_ldlInv_bits` (`KLANodes.lean:53`) and `H_gramDefect_bits` (`KLANodes.lean:187`).
The alias `contrCertOfLDL_bits_proof` (same type) is the name requested by the workflow task.

Source: learner.md Lemma 10, "[RIGOROUS algebra; SKETCH bits] The bit lengths are polynomial by
Bareiss/Hadamard"; skeleton plan: "entries of `gramDefect A` by clearing denominators (old
`sumSz`), then `ldlInv_bits`".

## Proof

`gramDefect_bits` gives entry size `σ = (r + s + 2)^{C₂}` for `1 − AᵀA`; `ldlInv_bits` at size `σ`
gives `LDLInv ((r + σ + 2)^{C₁}) r (gramDefect A)`, raised to `(r + s + 2)^{(C₂+2)C₁}` by
`pow_compose_le` and `LDLInv.mono`; `ldlInv_allQ` bounds every output rational of
`ldlQ r (gramDefect A)`.  Unfolding `contrCertOfLDL`, the `neg` branch is `none` (contradiction)
and in the `psd L' D'` branch the certificate is `(L'ᵀ, D')`, whose entries are entries of `L'`
(`Matrix.transpose_apply`) and of `D'`.
-/

namespace CritFPTAS.KLA.N

open Matrix Finset
open CriticalCounting.Ising.Cost
open CriticalCounting.Walks.Solve (schur qf_cons qf_schur schur_posDef)

/-- **[PROVED from `ldlInv_bits`, `gramDefect_bits`]** Bits of the certificate (learner.md
Lemma 10: "[RIGOROUS algebra; SKETCH bits] The bit lengths are polynomial by Bareiss/Hadamard").
Witness `C = (C₂ + 2) · C₁` with `C₁` from `ldlInv_bits` and `C₂` from `gramDefect_bits`. -/
theorem contrCertOfLDL_bits
    (H_ldlInv_bits : ∃ C : ℕ, ∀ (n s : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (S i j) ≤ s) →
      LDLInv ((n + s + 2) ^ C) n S)
    (H_gramDefect_bits : ∃ C : ℕ, ∀ (r s : ℕ) (A : Matrix (Fin r) (Fin r) ℚ), (∀ i j, sizeQ (A i j) ≤ s) →
      ∀ i j, sizeQ (gramDefect A i j) ≤ (r + s + 2) ^ C) :
    ∃ C : ℕ, ∀ (r s : ℕ) (A : Matrix (Fin r) (Fin r) ℚ) (L : Matrix (Fin r) (Fin r) ℚ)
      (D : Fin r → ℚ), (∀ i j, sizeQ (A i j) ≤ s) → contrCertOfLDL A = some (L, D) →
      (∀ i j, sizeQ (L i j) ≤ (r + s + 2) ^ C) ∧ ∀ i, sizeQ (D i) ≤ (r + s + 2) ^ C := by
  obtain ⟨C₁, h₁⟩ := H_ldlInv_bits
  obtain ⟨C₂, h₂⟩ := H_gramDefect_bits
  refine ⟨(C₂ + 2) * C₁, fun r s A L D hA h => ?_⟩
  have hinv : LDLInv ((r + s + 2) ^ ((C₂ + 2) * C₁)) r (gramDefect A) :=
    LDLInv.mono (pow_compose_le C₁ C₂ r s) (h₁ r _ (gramDefect A) (h₂ r s A hA))
  have hall := ldlInv_allQ hinv
  unfold contrCertOfLDL at h
  cases hr : ldlQ r (gramDefect A) with
  | neg x => rw [hr] at h; cases h
  | psd L' D' =>
    rw [hr] at h hall
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨fun i j => by rw [Matrix.transpose_apply]; exact hall.1 j i, hall.2⟩

/-- The same theorem under the name requested by the workflow task. -/
theorem contrCertOfLDL_bits_proof
    (H_ldlInv_bits : ∃ C : ℕ, ∀ (n s : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (S i j) ≤ s) →
      LDLInv ((n + s + 2) ^ C) n S)
    (H_gramDefect_bits : ∃ C : ℕ, ∀ (r s : ℕ) (A : Matrix (Fin r) (Fin r) ℚ), (∀ i j, sizeQ (A i j) ≤ s) →
      ∀ i j, sizeQ (gramDefect A i j) ≤ (r + s + 2) ^ C) :
    ∃ C : ℕ, ∀ (r s : ℕ) (A : Matrix (Fin r) (Fin r) ℚ) (L : Matrix (Fin r) (Fin r) ℚ)
      (D : Fin r → ℚ), (∀ i j, sizeQ (A i j) ≤ s) → contrCertOfLDL A = some (L, D) →
      (∀ i j, sizeQ (L i j) ≤ (r + s + 2) ^ C) ∧ ∀ i, sizeQ (D i) ≤ (r + s + 2) ^ C :=
  contrCertOfLDL_bits H_ldlInv_bits H_gramDefect_bits

end CritFPTAS.KLA.N
