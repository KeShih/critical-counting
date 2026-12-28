import CritFPTAS.RD14LDefs

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.RD14L.N

open Finset Real MeasureTheory
open CritFPTAS.AH CritFPTAS.RD14L

/-- Node proof for `reqCount_eq` (`packets.md:7`). -/
theorem reqCount_eq_proof {d : ℕ} : ReqCountEqStmt d := by
  intro t m Qlen S B w ρ η h
  classical
  unfold ReqSys.reqCount ReqSys.succSet
  calc
    (∑ j : Fin t, ∑ i : Fin (4 + 4),
        ∑ x ∈ univ.filter (fun x : ReqLab Qlen d =>
          1 ≤ (x.1 : ℕ) ∧ Fin.last (d + 1) ∉ List.ofFn x.2 ∧ S.succ w ρ η h j i (List.ofFn x.2)),
          1 / (B : ℝ) ^ (x.1 : ℕ))
      = ∑ y : ReqIdx t Qlen d,
          if 1 ≤ (y.2.2.1 : ℕ) ∧ Fin.last (d + 1) ∉ List.ofFn y.2.2.2 ∧
              S.succ w ρ η h y.1 y.2.1 (List.ofFn y.2.2.2)
            then 1 / (B : ℝ) ^ (y.2.2.1 : ℕ) else 0 := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_filter]
    _ = ∑ y : ReqIdx t Qlen d, ∑ q ∈ Icc 1 Qlen,
          if (y.2.2.1 : ℕ) = q ∧ Fin.last (d + 1) ∉ List.ofFn y.2.2.2 ∧
              S.succ w ρ η h y.1 y.2.1 (List.ofFn y.2.2.2)
            then ((B : ℝ)⁻¹) ^ q else 0 := by
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : 1 ≤ (y.2.2.1 : ℕ) ∧ Fin.last (d + 1) ∉ List.ofFn y.2.2.2 ∧
            S.succ w ρ η h y.1 y.2.1 (List.ofFn y.2.2.2)
        · rcases hy with ⟨h1, hsep, hsucc⟩
          rw [if_pos ⟨h1, hsep, hsucc⟩]
          symm
          rw [Finset.sum_eq_single (y.2.2.1 : ℕ)]
          · rw [if_pos ⟨rfl, hsep, hsucc⟩, one_div, inv_pow]
          · intro q _ hq
            exact if_neg fun hc => hq hc.1.symm
          · intro hmem
            exact absurd (Finset.mem_Icc.2 ⟨h1, Nat.le_of_lt_succ y.2.2.1.2⟩) hmem
        · rw [if_neg hy]
          symm
          refine Finset.sum_eq_zero fun q hq => if_neg fun hc => hy ?_
          exact ⟨hc.1 ▸ (Finset.mem_Icc.1 hq).1, hc.2⟩
    _ = ∑ q ∈ Icc 1 Qlen, ∑ y : ReqIdx t Qlen d,
          if (y.2.2.1 : ℕ) = q ∧ Fin.last (d + 1) ∉ List.ofFn y.2.2.2 ∧
              S.succ w ρ η h y.1 y.2.1 (List.ofFn y.2.2.2)
            then ((B : ℝ)⁻¹) ^ q else 0 := Finset.sum_comm
    _ = ∑ q ∈ Icc 1 Qlen, ((B : ℝ)⁻¹) ^ q *
          ((univ.filter fun y : ReqIdx t Qlen d => (y.2.2.1 : ℕ) = q ∧
            Fin.last (d + 1) ∉ List.ofFn y.2.2.2 ∧
            S.succ w ρ η h y.1 y.2.1 (List.ofFn y.2.2.2)).card : ℝ) := by
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        by_cases hy : (y.2.2.1 : ℕ) = q ∧ Fin.last (d + 1) ∉ List.ofFn y.2.2.2 ∧
            S.succ w ρ η h y.1 y.2.1 (List.ofFn y.2.2.2)
        · simp only [if_pos hy, Nat.cast_one, mul_one]
        · simp only [if_neg hy, Nat.cast_zero, mul_zero]

end CritFPTAS.RD14L.N
