import CritFPTAS.RD14LDefs

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.RD14L.N

open Finset Real MeasureTheory
open CritFPTAS.AH CritFPTAS.RD14L

/-- Node proof for `charge_card` (`packets.md:44`). -/
theorem charge_card_proof : ChargeCardStmt := by
  intro α S E₁ E₂ f R M hf hM
  have h1 : S.card = ∑ e ∈ S.image f, (S.filter fun y => f y = e).card :=
    Finset.card_eq_sum_card_image f S
  have h2 : ∑ e ∈ S.image f, (S.filter fun y => f y = e).card ≤ (S.image f).card * M := by
    calc ∑ e ∈ S.image f, (S.filter fun y => f y = e).card ≤ ∑ _e ∈ S.image f, M :=
          Finset.sum_le_sum fun e _ => hM e
      _ = (S.image f).card * M := by rw [Finset.sum_const, smul_eq_mul]
  have hsub : S.image f ⊆ (E₁ ∪ E₂).filter (fun e => e.2 ≤ R) := by
    intro e he
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 he
    obtain ⟨hmem, hR⟩ := hf y hy
    exact Finset.mem_filter.2 ⟨Finset.mem_union.2 hmem, hR⟩
  have h3 : ((E₁ ∪ E₂).filter (fun e => e.2 ≤ R)).card ≤
      ∑ r ∈ range (R + 1), (evCnt E₁ r + evCnt E₂ r) := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun e => e.2) (t := range (R + 1))
      (fun e he => by
        have hle : e.2 ≤ R := (Finset.mem_filter.1 he).2
        show e.2 ∈ range (R + 1)
        exact Finset.mem_range.2 (Nat.lt_succ_of_le hle))]
    refine Finset.sum_le_sum fun r _ => ?_
    unfold evCnt
    calc (((E₁ ∪ E₂).filter (fun e => e.2 ≤ R)).filter (fun e => e.2 = r)).card
        ≤ ((E₁.filter fun e => e.2 = r) ∪ (E₂.filter fun e => e.2 = r)).card := by
          apply Finset.card_le_card
          intro e he
          simp only [Finset.mem_filter, Finset.mem_union] at he ⊢
          tauto
      _ ≤ _ := Finset.card_union_le _ _
  calc S.card ≤ (S.image f).card * M := h1 ▸ h2
    _ ≤ ((E₁ ∪ E₂).filter (fun e => e.2 ≤ R)).card * M :=
        Nat.mul_le_mul_right _ (Finset.card_le_card hsub)
    _ ≤ (∑ r ∈ range (R + 1), (evCnt E₁ r + evCnt E₂ r)) * M := Nat.mul_le_mul_right _ h3
    _ = M * ∑ r ∈ range (R + 1), (evCnt E₁ r + evCnt E₂ r) := mul_comm _ _

end CritFPTAS.RD14L.N
