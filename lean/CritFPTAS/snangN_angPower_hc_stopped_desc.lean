import CritFPTAS.SCAngHC

/-!
# SC-ANG node `angPower_hc_stopped_desc` (obligation `snang`)

Node proof of the frozen statement `CritFPTAS.SCAng.angPower_hc_stopped_desc` (`SCAngNodes`, l. 101):
the stopped moment of ANG-POWER on hard-core **descent** trees, from the row-frame form
`angPower_hc_stopped` (passed as the explicit hypothesis `H_angPower_hc_stopped`, the frozen
statement written as a type; design log `reports/SCANG-design.md` §13.2).

Proof: a descent is a row frame (`IsHCDescent.toRows`) and on a descent the descent weight is the
row-frame weight (`hcW_eq_rowW`), both in `SCAngHC`. Same `s`.

Reuse: `CritFPTAS.SCAng.IsHCDescent.toRows`, `CritFPTAS.SCAng.hcW_eq_rowW` (SCAngHC). Nothing new is
defined.
-/

noncomputable section

open Finset CritFPTAS CritFPTAS.SCAng

namespace CritFPTAS.SCAng.N

/-- **ANG-POWER, descent form (stopped moment)** (node `angPower_hc_stopped_desc`). exterior.tex
Lemma `descend`: "Under the nominal stopped walk with uniform choices, `Ŵ^{ρ₊}` has bounded
expectation at any stopping time." The v1 statement on hard-core descent trees, now for every
`b ∈ (0, 2+2s]`; proved from the row-frame form `angPower_hc_stopped` (hypothesis
`H_angPower_hc_stopped`, verbatim the frozen statement). -/
theorem angPower_hc_stopped_desc
    (H_angPower_hc_stopped : ∀ {d : ℕ}, 2 ≤ d → ∀ {pbar : ℝ}, 0 ≤ pbar → pbar < 1 →
      ∃ s : ℝ, 0 < s ∧ ∀ b : ℝ, 0 < b → b ≤ 2 + 2 * s → ∀ lam t occ : List (Fin d) → ℝ,
        IsHCRows d pbar lam t occ → ∀ S : Finset (List (Fin d)), PrefixFree S →
          ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length * pathW (rowW d lam t occ) σ ^ b ≤ 1)
    {d : ℕ} (hd : 2 ≤ d) {pbar : ℝ} (hp0 : 0 ≤ pbar)
    (hp1 : pbar < 1) :
    ∃ s : ℝ, 0 < s ∧ ∀ b : ℝ, 0 < b → b ≤ 2 + 2 * s → ∀ lam t occ : List (Fin d) → ℝ,
      IsHCDescent d pbar lam t occ → ∀ S : Finset (List (Fin d)), PrefixFree S →
        ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length * pathW (hcW d t occ) σ ^ b ≤ 1 := by
  obtain ⟨s, hs, h⟩ := H_angPower_hc_stopped hd hp0 hp1
  refine ⟨s, hs, fun b hb hbs lam t occ hD S hS => ?_⟩
  rw [hcW_eq_rowW hD]
  exact h b hb hbs lam t occ hD.toRows S hS

/-- Alias under the name requested by the round-1 task text (`angPower_hc_stopped_desc_proof`);
identical to `N.angPower_hc_stopped_desc`. -/
theorem angPower_hc_stopped_desc_proof
    (H_angPower_hc_stopped : ∀ {d : ℕ}, 2 ≤ d → ∀ {pbar : ℝ}, 0 ≤ pbar → pbar < 1 →
      ∃ s : ℝ, 0 < s ∧ ∀ b : ℝ, 0 < b → b ≤ 2 + 2 * s → ∀ lam t occ : List (Fin d) → ℝ,
        IsHCRows d pbar lam t occ → ∀ S : Finset (List (Fin d)), PrefixFree S →
          ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length * pathW (rowW d lam t occ) σ ^ b ≤ 1)
    {d : ℕ} (hd : 2 ≤ d) {pbar : ℝ} (hp0 : 0 ≤ pbar)
    (hp1 : pbar < 1) :
    ∃ s : ℝ, 0 < s ∧ ∀ b : ℝ, 0 < b → b ≤ 2 + 2 * s → ∀ lam t occ : List (Fin d) → ℝ,
      IsHCDescent d pbar lam t occ → ∀ S : Finset (List (Fin d)), PrefixFree S →
        ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length * pathW (hcW d t occ) σ ^ b ≤ 1 :=
  angPower_hc_stopped_desc H_angPower_hc_stopped hd hp0 hp1

end CritFPTAS.SCAng.N
