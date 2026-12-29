import CritFPTAS.SCAngHC

/-!
# SC-ANG node `psh_hc` (obligation `snang`, round 1)

Proof of the frozen v2 statement `CritFPTAS.SCAng.psh_hc` (`SCAngNodes.lean:88`) from the frozen
statement `hc_rows_row` (`SCAngNodes.lean:54`), passed as the explicit hypothesis `H_hc_rows_row`
(node-file convention, `reports/SCANG-design.md` §13.2).

Source (G3 check M1): "Take any finite tree with branching ≤ d, activities ≤ λ_c, any assignment,
and a prefix-free set S. Then `Σ_{γ∈S} ∏_{t<|γ|} a_t ≤ C·(Σ_{γ∈S} d^{−|γ|})^{1−1/b}`." Here for
every `b ∈ [1, 2+2s]`, with `a = d⁻¹ · rowW` and `C = 1`.

Proof: the v1 proof of `psh_hc` (`frozen/snang-v0/SCAngHC.lean`) with the row-frame weight `rowW`
in place of `hcW` and the quantified exponent `b` in place of `2+2s`: `psh_uniform` at `K = 1`,
whose root and non-root row hypotheses are both the row bound `H_hc_rows_row` (rewritten through
`d · (d⁻¹ · x) = x`).

Reuse: `CritFPTAS.SCAng.psh_uniform`, `CritFPTAS.SCAng.rowW_nonneg` (sorry-free, `SCAngTree` /
`SCAngHC`), Mathlib `Finset.mul_sum`, `Real.one_rpow`.
-/

noncomputable section

open Finset CritFPTAS CritFPTAS.SCAng

namespace CritFPTAS.SCAng.N

/-- **PSH, hard-core row frame** (node `psh_hc`), proved from the frozen statement `hc_rows_row`.
G3 check M1: "Take any finite tree with branching ≤ d, activities ≤ λ_c, any assignment, and a
prefix-free set S. Then `Σ_{γ∈S} ∏_{t<|γ|} a_t ≤ C·(Σ_{γ∈S} d^{−|γ|})^{1−1/b}`." For every
`b ∈ [1, 2+2s]`, with `a = d⁻¹ · rowW` and `C = 1`. -/
theorem psh_hc_proof
    (H_hc_rows_row : ∀ {d : ℕ}, 2 ≤ d → ∀ {pbar : ℝ}, 0 ≤ pbar → pbar < 1 →
      ∃ s : ℝ, 0 < s ∧ ∀ b : ℝ, 0 < b → b ≤ 2 + 2 * s → ∀ lam t occ : List (Fin d) → ℝ,
        IsHCRows d pbar lam t occ → ∀ γ : List (Fin d),
          ∑ i, (d : ℝ)⁻¹ * rowW d lam t occ γ i ^ b ≤ 1)
    {d : ℕ} (hd : 2 ≤ d) {pbar : ℝ} (hp0 : 0 ≤ pbar) (hp1 : pbar < 1) :
    ∃ s : ℝ, 0 < s ∧ ∀ b : ℝ, 1 ≤ b → b ≤ 2 + 2 * s → ∀ lam t occ : List (Fin d) → ℝ,
      IsHCRows d pbar lam t occ → ∀ S : Finset (List (Fin d)), PrefixFree S →
        ∑ γ ∈ S, pathW (fun δ i => (d : ℝ)⁻¹ * rowW d lam t occ δ i) γ ≤
          (∑ γ ∈ S, ((d : ℝ)⁻¹) ^ γ.length) ^ (1 - b⁻¹) := by
  obtain ⟨s, hs, hrow⟩ := H_hc_rows_row hd hp0 hp1
  have hdpos : (0 : ℝ) < d := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  refine ⟨s, hs, fun b hb1 hbs lam t occ hR S hS => ?_⟩
  have hb0 : 0 < b := by linarith
  have e : ∀ δ i, (d : ℝ) * ((d : ℝ)⁻¹ * rowW d lam t occ δ i) = rowW d lam t occ δ i :=
    fun δ i => by field_simp
  have h := psh_uniform (fun δ i => (d : ℝ)⁻¹ * rowW d lam t occ δ i)
    (fun δ i => mul_nonneg (by positivity) (rowW_nonneg d lam t occ δ i)) hdpos
    (b := b) (K := 1) hb1 le_rfl
    (by simp only [e]; rw [mul_sum]; exact hrow b hb0 hbs lam t occ hR [])
    (fun γ _ => by simp only [e]; rw [mul_sum]; exact hrow b hb0 hbs lam t occ hR γ)
    S hS
  simpa only [Real.one_rpow, one_mul] using h

/-- The node-file convention name (`reports/SCANG-design.md` §13.2): `N.psh_hc` is `psh_hc_proof`. -/
alias psh_hc := psh_hc_proof

end CritFPTAS.SCAng.N
