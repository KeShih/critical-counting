import CritFPTAS.SCAngHC

/-!
# SC-ANG node `c5t_raised_full` (obligation `snang`, round 1 parallel proving)

Node proof of the frozen statement `CritFPTAS.SCAng.c5t_raised_full` (`SCAngNodes.lean` l. 134).
exterior.tex Lemma `raised` (activity raise dropped, R-2): "for `2≤b≤ρ₊`,
`E_i(e^{γ min(s,1)} w_i)^b ≤ 1−c E_i(Y_i−y_*)²` … The row inequality holds for arbitrary child
inputs in the compact range." Stated with the full inflation `e^{h t}` (`infW`).

Proof: the proof of `SCAngC5T.c5t_raised` without its `min` step. Termwise
`infW^b ≤ (d² P(λ_c) p_i)^{b/2}` (`infW_rpow_le`), then `crit_deficit` at `s = (b-2)/2`
(`1 + (b-2)/2 = b/2`) and `angDef_le_occDef`; constants `ρ = 2 + 2 s₁`, `c/C`.

Reused (exact names, all from `CritFPTAS.SCAngC5T`): `crit_deficit`, `angDef_le_occDef`,
`infW_rpow_le`, `rowMean`, `infW`, `angDef`, `occDef`. No assumptions (`may_assume` empty).
Imports `CritFPTAS.SCAngHC` only (never `CritFPTAS.SCAngNodes`).
-/

noncomputable section

open Finset CritFPTAS CritFPTAS.SCAng

namespace CritFPTAS.SCAng.N

/-- **Raised row inequality with full inflation** (node `c5t_raised_full`). exterior.tex Lemma
`raised` (activity raise dropped, R-2): "for `2≤b≤ρ₊`, `E_i(e^{γ min(s,1)} w_i)^b ≤ 1−c E_i(Y_i−y_*)²`
… The row inequality holds for arbitrary child inputs in the compact range." Stated with the full
inflation `e^{h t}` (`infW`), which dominates `e^{h min(t,1)}`; so it implies `c5t_raised`. -/
theorem c5t_raised_full_proof {d : ℕ} (hd : 2 ≤ d) {pbar : ℝ} (hp0 : 0 ≤ pbar) (hp1 : pbar < 1) :
    ∃ ρ c : ℝ, 2 < ρ ∧ 0 < c ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∀ lam t : ℝ, 0 ≤ lam → lam ≤ lamc d →
      0 ≤ t → ∀ p : Fin d → ℝ, (∀ i, 0 ≤ p i) → (∀ i, p i ≤ pbar) →
        rowMean b (infW d lam t p) ≤ 1 - c * angDef p := by
  obtain ⟨s₁, c, hs₁, _hs₁1, hc, hdef⟩ := crit_deficit hd hp0 hp1
  obtain ⟨C, hC, hang⟩ := angDef_le_occDef hd hp0 hp1
  refine ⟨2 + 2 * s₁, c / C, by linarith, div_pos hc hC, ?_⟩
  intro b hb2 hbρ lam t hl0 hl ht p h0 hpb
  have h1 : ∀ i, p i < 1 := fun i => lt_of_le_of_lt (hpb i) hp1
  have hD := hdef ((b - 2) / 2) (by linarith) (by linarith) p h0 hpb
  rw [show 1 + (b - 2) / 2 = b / 2 by ring] at hD
  have hA := hang p h0 hpb
  have hsum : rowMean b (infW d lam t p)
      ≤ (d : ℝ)⁻¹ * ∑ i, ((d : ℝ) ^ 2 * parentOcc (lamc d) p * p i) ^ (b / 2) := by
    unfold rowMean
    exact mul_le_mul_of_nonneg_left
      (sum_le_sum fun i _ => infW_rpow_le hd hl0 hl ht h0 h1 i (by linarith)) (by positivity)
  have hcA : c / C * angDef p ≤ c * occDef p := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hC]
    nlinarith [mul_le_mul_of_nonneg_left hA hc.le]
  linarith

/-- Alias under the node name (convention of `reports/SCANG-design.md` §13.2). -/
theorem c5t_raised_full {d : ℕ} (hd : 2 ≤ d) {pbar : ℝ} (hp0 : 0 ≤ pbar) (hp1 : pbar < 1) :
    ∃ ρ c : ℝ, 2 < ρ ∧ 0 < c ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∀ lam t : ℝ, 0 ≤ lam → lam ≤ lamc d →
      0 ≤ t → ∀ p : Fin d → ℝ, (∀ i, 0 ≤ p i) → (∀ i, p i ≤ pbar) →
        rowMean b (infW d lam t p) ≤ 1 - c * angDef p :=
  c5t_raised_full_proof hd hp0 hp1

end CritFPTAS.SCAng.N
