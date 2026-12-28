import CritFPTAS.klakitDefsLA

/-!
# klakit node `ldlInv_bits` (Bareiss bit bounds, assembled from its v1 sub-nodes)

Frozen statement: `KLANodes.lean` (`CritFPTAS.KLA.ldlInv_bits`, v0 statement unchanged); design
report `formalization/reports/KLA-design.md` §12.5–§12.6.  `may_assume`: `ldlLev_bits` (LEV),
`ldlInv_of_lev` (INV), each taken as an explicit hypothesis whose type is the frozen statement
verbatim.  Written by the round-1 planner (it is two lines; it also checks that the split of the
Bareiss node composes).

Source: "`ldlQ_bits` (Bareiss)" and "**Main new risk:** the Bareiss bit bounds of the elimination
witness", COMPUTABLE-SIMPLIFIED §3 Step 2.

## Proof

LEV gives `LDLLev σ n S` with `σ = (n + s + 2)^{C₁}`; INV turns it into
`LDLInv ((n + σ + 2)^{C₂}) n S`; `pow_compose_le` bounds `(n + σ + 2)^{C₂} ≤ (n + s + 2)^{(C₁+2)C₂}`
and `LDLInv.mono` raises the bound.
-/

namespace CritFPTAS.KLA.N

open CriticalCounting.Ising.Cost

theorem ldlInv_bits
    (H_ldlLev_bits : ∃ C : ℕ, ∀ (n s : ℕ) (S : Matrix (Fin n) (Fin n) ℚ),
      (∀ i j, sizeQ (S i j) ≤ s) → LDLLev ((n + s + 2) ^ C) n S)
    (H_ldlInv_of_lev : ∃ C : ℕ, ∀ (n σ : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), LDLLev σ n S →
      LDLInv ((n + σ + 2) ^ C) n S) :
    ∃ C : ℕ, ∀ (n s : ℕ) (S : Matrix (Fin n) (Fin n) ℚ), (∀ i j, sizeQ (S i j) ≤ s) →
      LDLInv ((n + s + 2) ^ C) n S := by
  obtain ⟨C₁, h₁⟩ := H_ldlLev_bits
  obtain ⟨C₂, h₂⟩ := H_ldlInv_of_lev
  exact ⟨(C₁ + 2) * C₂, fun n s S hs =>
    LDLInv.mono (pow_compose_le C₂ C₁ n s) (h₂ n _ S (h₁ n s S hs))⟩

end CritFPTAS.KLA.N
