import CritFPTAS.SCAngHC

/-!
# SC-ANG node `hc_rows_row` (obligation `snang`)

Proof of the frozen statement `CritFPTAS.SCAng.hc_rows_row` (`SCAngNodes.lean:54`, frozen v2,
sha256 `dcc81a52…` of `SCAngNodes.lean`, design log `reports/SCANG-design.md` §12.5, §13.3).
`may_assume`: none.

Proof: the (C5) global-exponent bound `c5_global_b` (`SCAngC5T`) at row `γ`, with parent activity
`lam γ`, clock `t γ` and child inputs `j ↦ occ (γ ++ [j])` supplied by the fields of `IsHCRows`;
the row-frame weight `rowW d lam t occ γ` is definitionally `infW d (lam γ) (t γ) (occ ∘ child γ)`,
and `rowMean b x = d⁻¹ * ∑ᵢ xᵢ^b` is turned into `∑ᵢ d⁻¹ * xᵢ^b` by `Finset.mul_sum`.

No new hypotheses; the main theorem `hc_rows_row` follows the node convention (§13.2), and
`hc_rows_row_proof` is the same statement under the name requested by the workflow.
-/

open Finset CritFPTAS CritFPTAS.SCAng

namespace CritFPTAS.SCAng.N

/-- **Row condition on the row frame** (node `hc_rows_row`). observations.md:76: "Cap the parent
activity at `λ_c e^{-t1_D}` in each factor, always using the same child inputs even in computing the
capped parent. By (C5), for some `a>2` the `a`-powers of the capped factors, divided by `d`, form a
substochastic transition from every noninitial row." G3 check S12: "one global `b` also serves (C5)
and (P16)." Here for every exponent `b ∈ (0, 2+2s]` at once, with the inflated weights `rowW`. -/
theorem hc_rows_row {d : ℕ} (hd : 2 ≤ d) {pbar : ℝ} (hp0 : 0 ≤ pbar) (hp1 : pbar < 1) :
    ∃ s : ℝ, 0 < s ∧ ∀ b : ℝ, 0 < b → b ≤ 2 + 2 * s → ∀ lam t occ : List (Fin d) → ℝ,
      IsHCRows d pbar lam t occ → ∀ γ : List (Fin d),
        ∑ i, (d : ℝ)⁻¹ * rowW d lam t occ γ i ^ b ≤ 1 := by
  obtain ⟨s, hs, h⟩ := c5_global_b hd hp0 hp1
  refine ⟨s, hs, fun b hb hbs lam t occ hR γ => ?_⟩
  have := h b hb hbs (lam γ) (t γ) (hR.lam_nonneg γ) (hR.lam_le γ) (hR.t_nonneg γ)
    (fun j => occ (γ ++ [j])) (fun j => hR.child_nonneg γ j) (fun j => hR.child_le γ j)
  unfold rowMean at this
  rw [← mul_sum]
  exact this

/-- The frozen statement of `hc_rows_row`, verbatim, under the workflow name. -/
theorem hc_rows_row_proof {d : ℕ} (hd : 2 ≤ d) {pbar : ℝ} (hp0 : 0 ≤ pbar) (hp1 : pbar < 1) :
    ∃ s : ℝ, 0 < s ∧ ∀ b : ℝ, 0 < b → b ≤ 2 + 2 * s → ∀ lam t occ : List (Fin d) → ℝ,
      IsHCRows d pbar lam t occ → ∀ γ : List (Fin d),
        ∑ i, (d : ℝ)⁻¹ * rowW d lam t occ γ i ^ b ≤ 1 :=
  hc_rows_row hd hp0 hp1

end CritFPTAS.SCAng.N
