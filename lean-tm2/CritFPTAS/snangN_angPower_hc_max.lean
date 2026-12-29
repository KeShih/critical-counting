import CritFPTAS.SCAngHC

/-!
# SC-ANG node `angPower_hc_max` (obligation `snang`, round 1)

Proof of the frozen v2 statement `CritFPTAS.SCAng.angPower_hc_max` (`SCAngNodes.lean:77`) from the
frozen statement `hc_rows_row` (`SCAngNodes.lean:54`), taken as the explicit hypothesis
`H_hc_rows_row` (assumption graph of `SCAngNodes`: `angPower_hc_max ← hc_rows_row`).

Source: exterior.tex Lemma `descend`: "Its running maximum before stopping, with exponent any fixed
positive `b<ρ₊` on `Ŵ`, has bounded expectation." clocks.md §2: "Its maximum has bounded moments of
every smaller positive order, by the first crossing bound."

Proof (reuse): the v1 proof of `angPower_hc_max` (`frozen/snang-v0/SCAngHC.lean`) with
`hcW → rowW`, `hcW_nonneg → rowW_nonneg`, `hc_row → H_hc_rows_row`: the generic maximal-moment
bound `maxMoment_le` (`SCAngTree`) at `μ = d⁻¹` (substochastic by `sum_inv_d`), `K = 1`, with the
root and non-root row conditions both given by `H_hc_rows_row` at the quantified exponent `b`;
`pathW_const` rewrites `pathW (fun _ _ => d⁻¹) (List.ofFn f)` to `(d⁻¹)^T`.

This file imports only `CritFPTAS.SCAngHC` (never `CritFPTAS.SCAngNodes`).
-/

noncomputable section

open Finset CritFPTAS CritFPTAS.SCAng

namespace CritFPTAS.SCAng.N

/-- **ANG-POWER, hard-core row frame (maximal moments)**, from the row condition `hc_rows_row`.
exterior.tex Lemma `descend`: "Its running maximum before stopping, with exponent any fixed positive
`b<ρ₊` on `Ŵ`, has bounded expectation." The conclusion is verbatim the frozen statement
`CritFPTAS.SCAng.angPower_hc_max` (`SCAngNodes.lean:77`); the hypothesis `H_hc_rows_row` is verbatim
the frozen statement `CritFPTAS.SCAng.hc_rows_row` (`SCAngNodes.lean:54`) written as a type. -/
theorem angPower_hc_max_proof
    (H_hc_rows_row : ∀ {d : ℕ}, 2 ≤ d → ∀ {pbar : ℝ}, 0 ≤ pbar → pbar < 1 →
      ∃ s : ℝ, 0 < s ∧ ∀ b : ℝ, 0 < b → b ≤ 2 + 2 * s → ∀ lam t occ : List (Fin d) → ℝ,
        IsHCRows d pbar lam t occ → ∀ γ : List (Fin d),
          ∑ i, (d : ℝ)⁻¹ * rowW d lam t occ γ i ^ b ≤ 1)
    {d : ℕ} (hd : 2 ≤ d) {pbar : ℝ} (hp0 : 0 ≤ pbar) (hp1 : pbar < 1) :
    ∃ s : ℝ, 0 < s ∧ ∀ b : ℝ, 0 < b → b ≤ 2 + 2 * s → ∀ p : ℝ, 0 < p → p < b →
      ∀ lam t occ : List (Fin d) → ℝ, IsHCRows d pbar lam t occ → ∀ T : ℕ,
        ∑ f : Fin T → Fin d, ((d : ℝ)⁻¹) ^ T * maxW (rowW d lam t occ) (List.ofFn f) ^ p ≤
          maxMomentC 1 b p := by
  obtain ⟨s, hs, hrow⟩ := H_hc_rows_row hd hp0 hp1
  refine ⟨s, hs, fun b hb hbs p hp hpb lam t occ hR T => ?_⟩
  have h := maxMoment_le (fun _ _ => (d : ℝ)⁻¹) (rowW d lam t occ) (fun _ _ => by positivity)
    (fun _ => (sum_inv_d hd).le) (rowW_nonneg d lam t occ) hp hpb le_rfl
    (hrow b hb hbs lam t occ hR [])
    (fun γ _ => hrow b hb hbs lam t occ hR γ) T
  simpa only [pathW_const, List.length_ofFn] using h

/-- Name used by the assembly plan of `reports/SCANG-design.md` §13.2/§13.4 (`N.<node>`). -/
alias angPower_hc_max := angPower_hc_max_proof

end CritFPTAS.SCAng.N

end
