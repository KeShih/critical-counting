import CritFPTAS.SCAngHC

/-!
# SC-ANG node `c5t_common` (obligation `snang`, round 1 parallel proving)

Proof of the frozen statement `CritFPTAS.SCAng.c5t_common` (`SCAngNodes.lean:148`) from the frozen
statements `c5t_raised_full`, `angPower_hc_stopped`, `angPower_hc_max`, `psh_hc` (`may_assume`),
taken as the explicit hypotheses `H_c5t_raised_full`, `H_angPower_hc_stopped`, `H_angPower_hc_max`,
`H_psh_hc` (node-file convention of `reports/SCANG-design.md` §13.2; each hypothesis is verbatim the
frozen statement, binders as in §13.2).

PARAMS-SC: "One record of the constant order … with one global b". Every exponent range of the six
conjuncts is downward closed, so one `ρ := min` of the six exponents and `c := min` of the two
constants serve all of them.

Proof (bookkeeping only): `(ρ₁, c₁)` from `H_c5t_raised_full`, `(ρ₂, c₂)` from `c5t_removed_slot`
(SCAngC5T, proved), `s₃` from `c5_global_b` (SCAngC5T, proved), `s₄, s₅, s₆` from
`H_angPower_hc_stopped`, `H_angPower_hc_max`, `H_psh_hc`;
`ρ = min ρ₁ (min ρ₂ (min (2+2s₃) (min (2+2s₄) (min (2+2s₅) (2+2s₆)))))`, `c = min c₁ c₂`. Each
conjunct restricts `b ≤ ρ` to the exponent bound of its source by `min_le_left`/`min_le_right` and
`le_trans`; conjunct 2 uses `0 ≤ angDef p` to pass from `c₁` to `c ≤ c₁`, conjunct 3 uses `c ≤ c₂`.
Template: the reviewer's `probe_common_rho` (`scratch/snangrev/Probe.lean`).

Reused (exact names): `CritFPTAS.SCAng.c5t_removed_slot`, `CritFPTAS.SCAng.c5_global_b`,
`CritFPTAS.SCAng.angDef`, `CritFPTAS.SCAng.rowMean`, `CritFPTAS.SCAng.infW` (SCAngC5T);
`CritFPTAS.SCAng.rowW`, `CritFPTAS.SCAng.IsHCRows` (SCAngHC); `CritFPTAS.SCAng.pathW`,
`CritFPTAS.SCAng.maxW`, `CritFPTAS.SCAng.maxMomentC`, `CritFPTAS.SCAng.PrefixFree` (SCAngTree);
Mathlib `min_le_left`, `min_le_right`, `lt_min`, `le_min`. Imports `CritFPTAS.SCAngHC` only (never
`CritFPTAS.SCAngNodes`).
-/

open Finset CritFPTAS CritFPTAS.SCAng

namespace CritFPTAS.SCAng.N

/-- The angular deficit is nonnegative (a nonnegative multiple of a sum of squares). -/
private theorem c5t_common_angDef_nonneg {d : ℕ} (p : Fin d → ℝ) : 0 ≤ angDef p := by
  unfold angDef; positivity

/-- **The common exponent record** (node `c5t_common`; PARAMS-SC), from the frozen statements
`c5t_raised_full`, `angPower_hc_stopped`, `angPower_hc_max`, `psh_hc`. SPINCORE-SIMPLIFIED §3.3,
PARAMS-SC: "One record of the constant order … with one global b". exterior.tex: "There exist
`ρ₊>2` … for `2≤b≤ρ₊`" (Lemma `raised`), "`Ŵ^{ρ₊}` has bounded expectation at any stopping time. Its
running maximum before stopping, with exponent any fixed positive `b<ρ₊` on `Ŵ`, has bounded
expectation" (Lemma `descend`), "`1−E_j w_j^{ρ₊}+d^{−1}w_i^{ρ₊}≥c_d`" (removedslot), and
`ρ₋ = ρ₊/(ρ₊−1)` in (firstholder). The conclusion is verbatim the frozen statement
`CritFPTAS.SCAng.c5t_common`; each hypothesis `H_<node>` is verbatim the frozen statement `<node>`. -/
theorem c5t_common_proof
    (H_c5t_raised_full : ∀ {d : ℕ}, 2 ≤ d → ∀ {pbar : ℝ}, 0 ≤ pbar → pbar < 1 →
      ∃ ρ c : ℝ, 2 < ρ ∧ 0 < c ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∀ lam t : ℝ, 0 ≤ lam → lam ≤ lamc d →
        0 ≤ t → ∀ p : Fin d → ℝ, (∀ i, 0 ≤ p i) → (∀ i, p i ≤ pbar) →
          rowMean b (infW d lam t p) ≤ 1 - c * angDef p)
    (H_angPower_hc_stopped : ∀ {d : ℕ}, 2 ≤ d → ∀ {pbar : ℝ}, 0 ≤ pbar → pbar < 1 →
      ∃ s : ℝ, 0 < s ∧ ∀ b : ℝ, 0 < b → b ≤ 2 + 2 * s → ∀ lam t occ : List (Fin d) → ℝ,
        IsHCRows d pbar lam t occ → ∀ S : Finset (List (Fin d)), PrefixFree S →
          ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length * pathW (rowW d lam t occ) σ ^ b ≤ 1)
    (H_angPower_hc_max : ∀ {d : ℕ}, 2 ≤ d → ∀ {pbar : ℝ}, 0 ≤ pbar → pbar < 1 →
      ∃ s : ℝ, 0 < s ∧ ∀ b : ℝ, 0 < b → b ≤ 2 + 2 * s → ∀ p : ℝ, 0 < p → p < b →
        ∀ lam t occ : List (Fin d) → ℝ, IsHCRows d pbar lam t occ → ∀ T : ℕ,
          ∑ f : Fin T → Fin d, ((d : ℝ)⁻¹) ^ T * maxW (rowW d lam t occ) (List.ofFn f) ^ p ≤
            maxMomentC 1 b p)
    (H_psh_hc : ∀ {d : ℕ}, 2 ≤ d → ∀ {pbar : ℝ}, 0 ≤ pbar → pbar < 1 →
      ∃ s : ℝ, 0 < s ∧ ∀ b : ℝ, 1 ≤ b → b ≤ 2 + 2 * s → ∀ lam t occ : List (Fin d) → ℝ,
        IsHCRows d pbar lam t occ → ∀ S : Finset (List (Fin d)), PrefixFree S →
          ∑ γ ∈ S, pathW (fun δ i => (d : ℝ)⁻¹ * rowW d lam t occ δ i) γ ≤
            (∑ γ ∈ S, ((d : ℝ)⁻¹) ^ γ.length) ^ (1 - b⁻¹))
    {d : ℕ} (hd : 2 ≤ d) {pbar : ℝ} (hp0 : 0 ≤ pbar) (hp1 : pbar < 1) :
    ∃ ρ c : ℝ, 2 < ρ ∧ 0 < c ∧
      (∀ b : ℝ, 0 < b → b ≤ ρ → ∀ lam t : ℝ, 0 ≤ lam → lam ≤ lamc d → 0 ≤ t →
        ∀ p : Fin d → ℝ, (∀ i, 0 ≤ p i) → (∀ i, p i ≤ pbar) →
          rowMean b (infW d lam t p) ≤ 1) ∧
      (∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∀ lam t : ℝ, 0 ≤ lam → lam ≤ lamc d → 0 ≤ t →
        ∀ p : Fin d → ℝ, (∀ i, 0 ≤ p i) → (∀ i, p i ≤ pbar) →
          rowMean b (infW d lam t p) ≤ 1 - c * angDef p) ∧
      (∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∀ lam t : ℝ, 0 ≤ lam → lam ≤ lamc d → 0 ≤ t →
        ∀ p : Fin d → ℝ, (∀ i, 0 ≤ p i) → (∀ i, p i ≤ pbar) → ∀ i : Fin d,
          c ≤ 1 - rowMean b (infW d lam t p) + (d : ℝ)⁻¹ * infW d lam t p i ^ b) ∧
      (∀ b : ℝ, 0 < b → b ≤ ρ → ∀ lam t occ : List (Fin d) → ℝ, IsHCRows d pbar lam t occ →
        ∀ S : Finset (List (Fin d)), PrefixFree S →
          ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length * pathW (rowW d lam t occ) σ ^ b ≤ 1) ∧
      (∀ b : ℝ, 1 ≤ b → b ≤ ρ → ∀ lam t occ : List (Fin d) → ℝ, IsHCRows d pbar lam t occ →
        ∀ S : Finset (List (Fin d)), PrefixFree S →
          ∑ γ ∈ S, pathW (fun δ i => (d : ℝ)⁻¹ * rowW d lam t occ δ i) γ ≤
            (∑ γ ∈ S, ((d : ℝ)⁻¹) ^ γ.length) ^ (1 - b⁻¹)) ∧
      (∀ b : ℝ, 0 < b → b ≤ ρ → ∀ p : ℝ, 0 < p → p < b →
        ∀ lam t occ : List (Fin d) → ℝ, IsHCRows d pbar lam t occ → ∀ T : ℕ,
          ∑ f : Fin T → Fin d, ((d : ℝ)⁻¹) ^ T * maxW (rowW d lam t occ) (List.ofFn f) ^ p ≤
            maxMomentC 1 b p) := by
  obtain ⟨ρ₁, c₁, hρ₁, hc₁, h1⟩ := H_c5t_raised_full hd hp0 hp1
  obtain ⟨ρ₂, c₂, hρ₂, hc₂, h2⟩ := c5t_removed_slot hd hp0 hp1
  obtain ⟨s₃, hs₃, h3⟩ := c5_global_b hd hp0 hp1
  obtain ⟨s₄, hs₄, h4⟩ := H_angPower_hc_stopped hd hp0 hp1
  obtain ⟨s₅, hs₅, h5⟩ := H_angPower_hc_max hd hp0 hp1
  obtain ⟨s₆, hs₆, h6⟩ := H_psh_hc hd hp0 hp1
  set ρ : ℝ := min ρ₁ (min ρ₂ (min (2 + 2 * s₃) (min (2 + 2 * s₄) (min (2 + 2 * s₅)
    (2 + 2 * s₆))))) with hρdef
  -- the six exponent bounds
  have e1 : ρ ≤ ρ₁ := min_le_left _ _
  have e2 : ρ ≤ ρ₂ := (min_le_right _ _).trans (min_le_left _ _)
  have e3 : ρ ≤ 2 + 2 * s₃ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have e4 : ρ ≤ 2 + 2 * s₄ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))
  have e5 : ρ ≤ 2 + 2 * s₅ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))))
  have e6 : ρ ≤ 2 + 2 * s₆ :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _))))
  have hρ : 2 < ρ :=
    lt_min hρ₁ (lt_min hρ₂ (lt_min (by linarith) (lt_min (by linarith)
      (lt_min (by linarith) (by linarith)))))
  have hcc₁ : min c₁ c₂ ≤ c₁ := min_le_left _ _
  have hcc₂ : min c₁ c₂ ≤ c₂ := min_le_right _ _
  refine ⟨ρ, min c₁ c₂, hρ, lt_min hc₁ hc₂, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1) the global row bound on `(0, ρ]`
    intro b hb hbρ lam t hl0 hl ht p h0 hpb
    exact h3 b hb (hbρ.trans e3) lam t hl0 hl ht p h0 hpb
  · -- (2) the raised deficit on `[2, ρ]`, with `c ≤ c₁` and `0 ≤ angDef p`
    intro b hb2 hbρ lam t hl0 hl ht p h0 hpb
    have hD := h1 b hb2 (hbρ.trans e1) lam t hl0 hl ht p h0 hpb
    have hA := c5t_common_angDef_nonneg p
    have : min c₁ c₂ * angDef p ≤ c₁ * angDef p := mul_le_mul_of_nonneg_right hcc₁ hA
    linarith
  · -- (3) the removed slot on `[2, ρ]`, with `c ≤ c₂`
    intro b hb2 hbρ lam t hl0 hl ht p h0 hpb i
    exact hcc₂.trans (h2 b hb2 (hbρ.trans e2) lam t hl0 hl ht p h0 hpb i)
  · -- (4) the stopped moment on `(0, ρ]`
    intro b hb hbρ lam t occ hR S hS
    exact h4 b hb (hbρ.trans e4) lam t occ hR S hS
  · -- (5) PSH on `[1, ρ]`
    intro b hb1 hbρ lam t occ hR S hS
    exact h6 b hb1 (hbρ.trans e6) lam t occ hR S hS
  · -- (6) the maximal moments, `0 < p < b ≤ ρ`
    intro b hb hbρ p hp hpb lam t occ hR T
    exact h5 b hb (hbρ.trans e5) p hp hpb lam t occ hR T

/-- The same theorem under the node-file name of `reports/SCANG-design.md` §13.2 (`N.<node>`), used
by the assembly `snangFinal` (§13.4). -/
theorem c5t_common
    (H_c5t_raised_full : ∀ {d : ℕ}, 2 ≤ d → ∀ {pbar : ℝ}, 0 ≤ pbar → pbar < 1 →
      ∃ ρ c : ℝ, 2 < ρ ∧ 0 < c ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∀ lam t : ℝ, 0 ≤ lam → lam ≤ lamc d →
        0 ≤ t → ∀ p : Fin d → ℝ, (∀ i, 0 ≤ p i) → (∀ i, p i ≤ pbar) →
          rowMean b (infW d lam t p) ≤ 1 - c * angDef p)
    (H_angPower_hc_stopped : ∀ {d : ℕ}, 2 ≤ d → ∀ {pbar : ℝ}, 0 ≤ pbar → pbar < 1 →
      ∃ s : ℝ, 0 < s ∧ ∀ b : ℝ, 0 < b → b ≤ 2 + 2 * s → ∀ lam t occ : List (Fin d) → ℝ,
        IsHCRows d pbar lam t occ → ∀ S : Finset (List (Fin d)), PrefixFree S →
          ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length * pathW (rowW d lam t occ) σ ^ b ≤ 1)
    (H_angPower_hc_max : ∀ {d : ℕ}, 2 ≤ d → ∀ {pbar : ℝ}, 0 ≤ pbar → pbar < 1 →
      ∃ s : ℝ, 0 < s ∧ ∀ b : ℝ, 0 < b → b ≤ 2 + 2 * s → ∀ p : ℝ, 0 < p → p < b →
        ∀ lam t occ : List (Fin d) → ℝ, IsHCRows d pbar lam t occ → ∀ T : ℕ,
          ∑ f : Fin T → Fin d, ((d : ℝ)⁻¹) ^ T * maxW (rowW d lam t occ) (List.ofFn f) ^ p ≤
            maxMomentC 1 b p)
    (H_psh_hc : ∀ {d : ℕ}, 2 ≤ d → ∀ {pbar : ℝ}, 0 ≤ pbar → pbar < 1 →
      ∃ s : ℝ, 0 < s ∧ ∀ b : ℝ, 1 ≤ b → b ≤ 2 + 2 * s → ∀ lam t occ : List (Fin d) → ℝ,
        IsHCRows d pbar lam t occ → ∀ S : Finset (List (Fin d)), PrefixFree S →
          ∑ γ ∈ S, pathW (fun δ i => (d : ℝ)⁻¹ * rowW d lam t occ δ i) γ ≤
            (∑ γ ∈ S, ((d : ℝ)⁻¹) ^ γ.length) ^ (1 - b⁻¹))
    {d : ℕ} (hd : 2 ≤ d) {pbar : ℝ} (hp0 : 0 ≤ pbar) (hp1 : pbar < 1) :
    ∃ ρ c : ℝ, 2 < ρ ∧ 0 < c ∧
      (∀ b : ℝ, 0 < b → b ≤ ρ → ∀ lam t : ℝ, 0 ≤ lam → lam ≤ lamc d → 0 ≤ t →
        ∀ p : Fin d → ℝ, (∀ i, 0 ≤ p i) → (∀ i, p i ≤ pbar) →
          rowMean b (infW d lam t p) ≤ 1) ∧
      (∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∀ lam t : ℝ, 0 ≤ lam → lam ≤ lamc d → 0 ≤ t →
        ∀ p : Fin d → ℝ, (∀ i, 0 ≤ p i) → (∀ i, p i ≤ pbar) →
          rowMean b (infW d lam t p) ≤ 1 - c * angDef p) ∧
      (∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∀ lam t : ℝ, 0 ≤ lam → lam ≤ lamc d → 0 ≤ t →
        ∀ p : Fin d → ℝ, (∀ i, 0 ≤ p i) → (∀ i, p i ≤ pbar) → ∀ i : Fin d,
          c ≤ 1 - rowMean b (infW d lam t p) + (d : ℝ)⁻¹ * infW d lam t p i ^ b) ∧
      (∀ b : ℝ, 0 < b → b ≤ ρ → ∀ lam t occ : List (Fin d) → ℝ, IsHCRows d pbar lam t occ →
        ∀ S : Finset (List (Fin d)), PrefixFree S →
          ∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length * pathW (rowW d lam t occ) σ ^ b ≤ 1) ∧
      (∀ b : ℝ, 1 ≤ b → b ≤ ρ → ∀ lam t occ : List (Fin d) → ℝ, IsHCRows d pbar lam t occ →
        ∀ S : Finset (List (Fin d)), PrefixFree S →
          ∑ γ ∈ S, pathW (fun δ i => (d : ℝ)⁻¹ * rowW d lam t occ δ i) γ ≤
            (∑ γ ∈ S, ((d : ℝ)⁻¹) ^ γ.length) ^ (1 - b⁻¹)) ∧
      (∀ b : ℝ, 0 < b → b ≤ ρ → ∀ p : ℝ, 0 < p → p < b →
        ∀ lam t occ : List (Fin d) → ℝ, IsHCRows d pbar lam t occ → ∀ T : ℕ,
          ∑ f : Fin T → Fin d, ((d : ℝ)⁻¹) ^ T * maxW (rowW d lam t occ) (List.ofFn f) ^ p ≤
            maxMomentC 1 b p) :=
  c5t_common_proof H_c5t_raised_full H_angPower_hc_stopped H_angPower_hc_max H_psh_hc hd hp0 hp1

end CritFPTAS.SCAng.N
