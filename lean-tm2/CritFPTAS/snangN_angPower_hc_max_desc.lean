import CritFPTAS.SCAngHC

/-!
# SC-ANG node `angPower_hc_max_desc` (obligation `snang`)

Proof of the frozen statement `CritFPTAS.SCAng.angPower_hc_max_desc` (`SCAngNodes`, line 111) from
the frozen statement `angPower_hc_max` (row frame), which is taken as the explicit hypothesis
`H_angPower_hc_max` (the `may_assume` entry of the plan, `reports/SCANG-design.md` §13.3).

Source sentence (exterior.tex Lemma `descend`): "Its running maximum before stopping, with exponent
any fixed positive `b<ρ₊` on `Ŵ`, has bounded expectation." The descent form is the row form
restricted to descents: a descent is a row frame (`IsHCDescent.toRows`) and its descent weight is
the row-frame weight (`hcW_eq_rowW`).

Reused (exact names, all in `CritFPTAS.SCAngHC`): `IsHCDescent.toRows`, `hcW_eq_rowW`.
No new definitions; the proof is complete.
-/

noncomputable section

open Finset CritFPTAS CritFPTAS.SCAng

namespace CritFPTAS.SCAng.N

/-- **ANG-POWER, descent form (maximal moments)**, from the row form `angPower_hc_max`.
exterior.tex Lemma `descend`: "Its running maximum before stopping, with exponent any fixed positive
`b<ρ₊` on `Ŵ`, has bounded expectation." The conclusion is verbatim the frozen statement
`CritFPTAS.SCAng.angPower_hc_max_desc`; the hypothesis is verbatim the frozen statement
`CritFPTAS.SCAng.angPower_hc_max`. -/
theorem angPower_hc_max_desc_proof
    (H_angPower_hc_max : ∀ {d : ℕ}, 2 ≤ d → ∀ {pbar : ℝ}, 0 ≤ pbar → pbar < 1 →
      ∃ s : ℝ, 0 < s ∧ ∀ b : ℝ, 0 < b → b ≤ 2 + 2 * s → ∀ p : ℝ, 0 < p → p < b →
        ∀ lam t occ : List (Fin d) → ℝ, IsHCRows d pbar lam t occ → ∀ T : ℕ,
          ∑ f : Fin T → Fin d, ((d : ℝ)⁻¹) ^ T * maxW (rowW d lam t occ) (List.ofFn f) ^ p ≤
            maxMomentC 1 b p)
    {d : ℕ} (hd : 2 ≤ d) {pbar : ℝ} (hp0 : 0 ≤ pbar) (hp1 : pbar < 1) :
    ∃ s : ℝ, 0 < s ∧ ∀ b : ℝ, 0 < b → b ≤ 2 + 2 * s → ∀ p : ℝ, 0 < p → p < b →
      ∀ lam t occ : List (Fin d) → ℝ, IsHCDescent d pbar lam t occ → ∀ T : ℕ,
        ∑ f : Fin T → Fin d, ((d : ℝ)⁻¹) ^ T * maxW (hcW d t occ) (List.ofFn f) ^ p ≤
          maxMomentC 1 b p := by
  obtain ⟨s, hs, h⟩ := H_angPower_hc_max hd hp0 hp1
  refine ⟨s, hs, fun b hb hbs p hp hpb lam t occ hD T => ?_⟩
  rw [hcW_eq_rowW hD]
  exact h b hb hbs p hp hpb lam t occ hD.toRows T

/-- The node theorem under the name of the node (assembly convention of
`reports/SCANG-design.md` §13.2). -/
alias angPower_hc_max_desc := angPower_hc_max_desc_proof

end CritFPTAS.SCAng.N

end
