import CritFPTAS.SCChainDefs

/-!
# SC-CHAIN node `stat_chain_bd` (`proof/chain.md:64`), proved sorry-free

Bounded-difference exponential moment under `AH.statLaw`, discharged directly from the frozen
`SPARSE-EMIT` interface `StatAzumaHyp d` (definitionally equal to `SCSparseEmit.StatAzumaStmt d`).
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCChain
namespace N

open Finset AH

/-- Node 8 (`proof/chain.md:64`): bounded-difference exponential moment under `AH.statLaw` from frozen `SPARSE-EMIT` `StatAzumaHyp`. -/
theorem stat_chain_bd_proof {d : ℕ} (hd : 2 ≤ d) (H_saz : StatAzumaHyp d) :
    StatChainBdStmt d := by
  intro t f c hc hf s
  have hsum : ∑ I : Fin t → Bool, statLaw d t I = 1 := statLaw_sum hd t
  have hpos : 0 < statExp d t (fun I => Real.exp (s * (f I - statExp d t f))) := by
    unfold statExp
    have hex : ∃ I : Fin t → Bool, 0 < statLaw d t I := by
      by_contra hall
      push Not at hall
      have hle : ∑ I : Fin t → Bool, statLaw d t I ≤ 0 :=
        sum_nonpos fun I _ => hall I
      linarith
    obtain ⟨I₀, hI₀⟩ := hex
    exact sum_pos' (fun I _ => mul_nonneg (statLaw_nonneg hd t I) (Real.exp_pos _).le)
      ⟨I₀, mem_univ I₀, mul_pos hI₀ (Real.exp_pos _)⟩
  rw [Real.log_le_iff_le_exp hpos]
  have hbound := H_saz t f c hc hf s
  have heq : s ^ 2 * ((qd d)⁻¹ ^ 2 * ∑ l : Fin t, c l ^ 2) / 2 =
      s ^ 2 / (2 * (qd d) ^ 2) * ∑ k : Fin t, c k ^ 2 := by
    rw [inv_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
    ring
  rwa [heq] at hbound

end N
end SCChain
end CritFPTAS
