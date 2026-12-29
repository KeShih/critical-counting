import CritFPTAS.SCAngHC

/-!
# SC-ANG node `angPower_hc_stopped` (obligation `snang`, round 1)

Proof of the frozen statement `CritFPTAS.SCAng.angPower_hc_stopped` (`SCAngNodes.lean:66`) from the
frozen statement `hc_rows_row` (`SCAngNodes.lean:54`), taken as the explicit hypothesis
`H_hc_rows_row` (node-file convention of `reports/SCANG-design.md` §13.2; `may_assume = [hc_rows_row]`).

Reused (no new infrastructure):
* `CritFPTAS.SCAng.stopMoment_le` (`SCAngTree`): the stopped-moment bound by iterating a row
  inequality over a prefix-free set, used with `μ ≡ d⁻¹`, `w = rowW d lam t occ`, `K = 1`;
* `CritFPTAS.SCAng.rowW_nonneg` (`SCAngHC`), `CritFPTAS.SCAng.pathW_const` (`SCAngTree`).

The proof is the planner's compiled proof in `scratch/snang/PlanConvTest.lean` (and the reviewer's
template `probe_rows_stopped` in `scratch/snangrev/Probe.lean`).

Remaining hypothesis: only `H_hc_rows_row`, which is verbatim the frozen statement `hc_rows_row`
(observations.md:76, row condition on the row frame), discharged at assembly (`snangFinal`).
-/

open Finset CritFPTAS CritFPTAS.SCAng

namespace CritFPTAS.SCAng.N

/-- **ANG-POWER, hard-core row frame (stopped moment)**, from the row lemma `hc_rows_row`.
exterior.tex Lemma `descend`: "Under the nominal stopped walk with uniform choices, `Ŵ^{ρ₊}` has
bounded expectation at any stopping time." The conclusion is verbatim the frozen statement
`CritFPTAS.SCAng.angPower_hc_stopped`; the hypothesis `H_hc_rows_row` is verbatim the frozen
statement `CritFPTAS.SCAng.hc_rows_row`. -/
theorem angPower_hc_stopped_proof
    (H_hc_rows_row : ∀ {d : ℕ}, 2 ≤ d → ∀ {pbar : ℝ}, 0 ≤ pbar → pbar < 1 →
      ∃ s : ℝ, 0 < s ∧ ∀ b : ℝ, 0 < b → b ≤ 2 + 2 * s → ∀ lam t occ : List (Fin d) → ℝ,
        IsHCRows d pbar lam t occ → ∀ γ : List (Fin d),
          ∑ i, (d : ℝ)⁻¹ * rowW d lam t occ γ i ^ b ≤ 1)
    {d : ℕ} (hd : 2 ≤ d) {pbar : ℝ} (hp0 : 0 ≤ pbar) (hp1 : pbar < 1) :
    ∃ s : ℝ, 0 < s ∧ ∀ b : ℝ, 0 < b → b ≤ 2 + 2 * s → ∀ lam t occ : List (Fin d) → ℝ,
      IsHCRows d pbar lam t occ → ∀ S : Finset (List (Fin d)), PrefixFree S →
        ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length * pathW (rowW d lam t occ) σ ^ b ≤ 1 := by
  obtain ⟨s, hs, hrow⟩ := H_hc_rows_row hd hp0 hp1
  refine ⟨s, hs, fun b hb hbs lam t occ hR S hS => ?_⟩
  have h := stopMoment_le (fun _ _ => (d : ℝ)⁻¹) (rowW d lam t occ) (fun _ _ => by positivity)
    (rowW_nonneg d lam t occ) le_rfl (hrow b hb hbs lam t occ hR [])
    (fun γ _ => hrow b hb hbs lam t occ hR γ) S hS
  simpa only [pathW_const] using h

/-- The same theorem under the node-file name of `reports/SCANG-design.md` §13.2 (`N.<node>`), used
by the assembly `snangFinal` (§13.4). -/
theorem angPower_hc_stopped
    (H_hc_rows_row : ∀ {d : ℕ}, 2 ≤ d → ∀ {pbar : ℝ}, 0 ≤ pbar → pbar < 1 →
      ∃ s : ℝ, 0 < s ∧ ∀ b : ℝ, 0 < b → b ≤ 2 + 2 * s → ∀ lam t occ : List (Fin d) → ℝ,
        IsHCRows d pbar lam t occ → ∀ γ : List (Fin d),
          ∑ i, (d : ℝ)⁻¹ * rowW d lam t occ γ i ^ b ≤ 1)
    {d : ℕ} (hd : 2 ≤ d) {pbar : ℝ} (hp0 : 0 ≤ pbar) (hp1 : pbar < 1) :
    ∃ s : ℝ, 0 < s ∧ ∀ b : ℝ, 0 < b → b ≤ 2 + 2 * s → ∀ lam t occ : List (Fin d) → ℝ,
      IsHCRows d pbar lam t occ → ∀ S : Finset (List (Fin d)), PrefixFree S →
        ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length * pathW (rowW d lam t occ) σ ^ b ≤ 1 :=
  angPower_hc_stopped_proof H_hc_rows_row hd hp0 hp1

end CritFPTAS.SCAng.N
