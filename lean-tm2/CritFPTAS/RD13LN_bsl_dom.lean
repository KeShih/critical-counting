import CritFPTAS.RD13LDefs

/-!
# RD13 node proof: `bsl_dom` (`readout.md:72`), from `n16_sq`
-/

noncomputable section

namespace CritFPTAS.RD13L.N

open Finset Real CritFPTAS.RD13L

/-- Pathwise domination of `Σ_j R⁰_j` by the (N17) score at `b₁ = 1` plus `B·Z` (`readout.md:72`). -/
theorem bsl_dom_proof (d : ℕ) (hN : N16SqStmt) : BslDomStmt d := by
  intro κ' CBs Bdum hκ' hCBs V _ _ P t Sp St ι D Zw hN16 hBC w hw σ τ
  have hsq : ∀ i ∈ D.rows w τ, D.fv w σ τ i ^ 2 ≤
      c16 κ' * rowBr κ' (D.Bv w σ τ i) (D.R w τ i) (D.A w σ τ i) (D.E w σ τ i) := by
    intro i hi
    obtain ⟨he, hE⟩ := hN16 w hw σ τ i hi
    rw [he]; exact hN κ' hκ' _ _ _ _ hE
  have hc16 : 0 ≤ c16 κ' := by
    unfold c16
    have : Real.exp (-κ') < 1 := by
      have h := Real.exp_lt_exp.2 (show -κ' < 0 by linarith); rwa [Real.exp_zero] at h
    have : 0 < 1 - Real.exp (-κ') := by linarith
    positivity
  have hbr0 : ∀ i, 0 ≤ rowBr κ' (D.Bv w σ τ i) (D.R w τ i) (D.A w σ τ i) (D.E w σ τ i) := by
    intro i
    unfold rowBr
    exact add_nonneg (sq_nonneg _) (sum_nonneg fun r _ =>
      mul_nonneg (Real.exp_pos _).le (add_nonneg (sq_nonneg _) (abs_nonneg _)))
  have key : ∑ i ∈ (D.rows w τ).filter (fun i => D.len w τ i = 0), D.fv w σ τ i ^ 2 ≤
      c16 κ' * D.score κ' 1 w σ τ := by
    calc ∑ i ∈ (D.rows w τ).filter (fun i => D.len w τ i = 0), D.fv w σ τ i ^ 2
        ≤ ∑ i ∈ (D.rows w τ).filter (fun i => D.len w τ i = 0),
            c16 κ' * (Real.exp (-(1 * (D.len w τ i : ℝ))) *
              rowBr κ' (D.Bv w σ τ i) (D.R w τ i) (D.A w σ τ i) (D.E w σ τ i)) := by
          refine sum_le_sum fun i hi => ?_
          rw [mem_filter] at hi
          rw [hi.2]
          simpa using hsq i hi.1
      _ ≤ ∑ i ∈ D.rows w τ, c16 κ' * (Real.exp (-(1 * (D.len w τ i : ℝ))) *
              rowBr κ' (D.Bv w σ τ i) (D.R w τ i) (D.A w σ τ i) (D.E w σ τ i)) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun i _ _ =>
            mul_nonneg hc16 (mul_nonneg (Real.exp_pos _).le (hbr0 i))
      _ = c16 κ' * D.score κ' 1 w σ τ := by rw [FcData.score, mul_sum]
  calc AH.bslSumW t (D.Bs w σ τ)
      ≤ CBs * ∑ i ∈ (D.rows w τ).filter (fun i => D.len w τ i = 0), D.fv w σ τ i ^ 2 +
          Bdum * Zw w := hBC w hw σ τ
    _ ≤ CBs * (c16 κ' * D.score κ' 1 w σ τ) + Bdum * Zw w := by
        gcongr
    _ = CBs * c16 κ' * D.score κ' 1 w σ τ + Bdum * Zw w := by ring

end CritFPTAS.RD13L.N
