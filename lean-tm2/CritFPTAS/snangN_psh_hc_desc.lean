import CritFPTAS.SCAngHC

/-!
# SC-ANG node `psh_hc_desc` (obligation `snang`, round 1)

Proof of the frozen statement `CritFPTAS.SCAng.psh_hc_desc` (`SCAngNodes.lean`, l. 121) from the
frozen statement `psh_hc` (row frame), taken as the explicit hypothesis `H_psh_hc` (written as a type,
binders as in `SCAngNodes`).

Route (design log §13.3): a descent tree is a row frame (`IsHCDescent.toRows`), and on a descent the
descent weight is the row-frame weight (`hcW_eq_rowW`); so the row form applies verbatim with the same
`s`. Reused: `CritFPTAS.SCAng.IsHCDescent.toRows`, `CritFPTAS.SCAng.hcW_eq_rowW` (both `SCAngHC`).
-/

noncomputable section

open Finset

namespace CritFPTAS.SCAng.N

open CritFPTAS CritFPTAS.SCAng

/-- **PSH, descent form** (node `psh_hc_desc`), from the row form `psh_hc`. G3 check M1: "Then
`Σ_{γ∈S} ∏_{t<|γ|} a_t ≤ C·(Σ_{γ∈S} d^{−|γ|})^{1−1/b}`." The v1 statement on descent trees, now
for every `b ∈ [1, 2+2s]`. -/
theorem psh_hc_desc_proof
    (H_psh_hc : ∀ {d : ℕ}, 2 ≤ d → ∀ {pbar : ℝ}, 0 ≤ pbar → pbar < 1 →
      ∃ s : ℝ, 0 < s ∧ ∀ b : ℝ, 1 ≤ b → b ≤ 2 + 2 * s → ∀ lam t occ : List (Fin d) → ℝ,
        IsHCRows d pbar lam t occ → ∀ S : Finset (List (Fin d)), PrefixFree S →
          ∑ γ ∈ S, pathW (fun δ i => (d : ℝ)⁻¹ * rowW d lam t occ δ i) γ ≤
            (∑ γ ∈ S, ((d : ℝ)⁻¹) ^ γ.length) ^ (1 - b⁻¹))
    {d : ℕ} (hd : 2 ≤ d) {pbar : ℝ} (hp0 : 0 ≤ pbar) (hp1 : pbar < 1) :
    ∃ s : ℝ, 0 < s ∧ ∀ b : ℝ, 1 ≤ b → b ≤ 2 + 2 * s → ∀ lam t occ : List (Fin d) → ℝ,
      IsHCDescent d pbar lam t occ → ∀ S : Finset (List (Fin d)), PrefixFree S →
        ∑ γ ∈ S, pathW (fun δ i => (d : ℝ)⁻¹ * hcW d t occ δ i) γ ≤
          (∑ γ ∈ S, ((d : ℝ)⁻¹) ^ γ.length) ^ (1 - b⁻¹) := by
  obtain ⟨s, hs, h⟩ := H_psh_hc hd hp0 hp1
  refine ⟨s, hs, fun b hb1 hb2 lam t occ hD S hS => ?_⟩
  rw [hcW_eq_rowW hD]
  exact h b hb1 hb2 lam t occ hD.toRows S hS

/-- The node theorem under the design-log name (§13.2 convention: `N.<node>`). -/
theorem psh_hc_desc
    (H_psh_hc : ∀ {d : ℕ}, 2 ≤ d → ∀ {pbar : ℝ}, 0 ≤ pbar → pbar < 1 →
      ∃ s : ℝ, 0 < s ∧ ∀ b : ℝ, 1 ≤ b → b ≤ 2 + 2 * s → ∀ lam t occ : List (Fin d) → ℝ,
        IsHCRows d pbar lam t occ → ∀ S : Finset (List (Fin d)), PrefixFree S →
          ∑ γ ∈ S, pathW (fun δ i => (d : ℝ)⁻¹ * rowW d lam t occ δ i) γ ≤
            (∑ γ ∈ S, ((d : ℝ)⁻¹) ^ γ.length) ^ (1 - b⁻¹))
    {d : ℕ} (hd : 2 ≤ d) {pbar : ℝ} (hp0 : 0 ≤ pbar) (hp1 : pbar < 1) :
    ∃ s : ℝ, 0 < s ∧ ∀ b : ℝ, 1 ≤ b → b ≤ 2 + 2 * s → ∀ lam t occ : List (Fin d) → ℝ,
      IsHCDescent d pbar lam t occ → ∀ S : Finset (List (Fin d)), PrefixFree S →
        ∑ γ ∈ S, pathW (fun δ i => (d : ℝ)⁻¹ * hcW d t occ δ i) γ ≤
          (∑ γ ∈ S, ((d : ℝ)⁻¹) ^ γ.length) ^ (1 - b⁻¹) :=
  psh_hc_desc_proof H_psh_hc hd hp0 hp1

end CritFPTAS.SCAng.N
