import CritFPTAS.RD14LDefs

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.RD14L.N

open Finset Real MeasureTheory
open CritFPTAS.AH CritFPTAS.RD14L

/-- Node proof for `pathwise_dom` (W-D §3.4 steps 1–2). -/
theorem pathwise_dom_proof {d : ℕ} (h1 : ChargeCardStmt) (h2 : PolyAbsorbStmt) (h3 : CountDomStmt)
    (h4 : ReqCountEqStmt d) : PathwiseStmt d := by
  intro c₀ cX Cs Ch Dn Cg C18 hc₀ hcX hCg hC18
  obtain ⟨B₀, hB₀⟩ := h3 c₀ cX (2 ^ Dn * Cs) Ch Cg C18 hc₀ hcX hCg hC18
  refine ⟨B₀, ?_⟩
  intro B hB V _ _ m P t Qlen S Sp St σf τf EG ES Zw hZw hChg hGeo w hw ρ η h
  rw [h4 t m Qlen S B w ρ η h]
  refine hB₀ B hB Qlen (fun q => ((S.succSet w ρ η h q).card : ℝ))
    (fun r => (evCnt (EG w) r : ℝ)) (fun r => (evCnt (ES w (σf η) (τf η)) r : ℝ)) (Zw w)
    (hZw w) (fun _ => Nat.cast_nonneg _) (fun _ => Nat.cast_nonneg _) (fun r => hGeo w hw r) ?_
  intro q hq
  obtain ⟨chg, hmem, hfib⟩ := hChg w hw ρ η h q (Finset.mem_Icc.1 hq).1
  have hnat : (S.succSet w ρ η h q).card ≤
      (2 ^ Dn * Cs) ^ q *
        ∑ r ∈ range (Ch * q + 1), (evCnt (EG w) r + evCnt (ES w (σf η) (τf η)) r) :=
    (h1 (S.succSet w ρ η h q) (EG w) (ES w (σf η) (τf η)) chg (Ch * q) ((1 + q) ^ Dn * Cs ^ q)
      hmem hfib).trans (Nat.mul_le_mul_right _ (h2 q Dn Cs))
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sum, Nat.cast_add] using
    (Nat.cast_le (α := ℝ)).2 hnat

end CritFPTAS.RD14L.N
