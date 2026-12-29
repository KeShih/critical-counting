import CritFPTAS.SCHeatDefs

/-!
# SC-HEAT node `weak` — proof (node file; planning round v2 convention test)

Obligation `scheat`; design log `formalization/reports/SCHEAT-design.md` §11 (plan). This file
proves the frozen statement `CritFPTAS.SCHeat.weak` of `SCHeatNodes.lean` (restated verbatim below
under `CritFPTAS.SCHeat.N`) from its single `may_assume` entry `weak_pt`, taken as the explicit
hypothesis `H_weak_pt` (verbatim the frozen statement of `weak_pt`). It does **not** import
`SCHeatNodes`.

Proof: `weak` is `weak_pt` without its pointwise conjunct, at the block height `L = L₀`.
Reused: nothing beyond the definitions of `SCHeatDefs`.
-/

noncomputable section

open Finset

namespace CritFPTAS.SCHeat.N

open CritFPTAS CritFPTAS.SCAng CritFPTAS.SCRP CritFPTAS.SCAn.Poisson

/-- **The weak estimate** (node `weak`; verbatim restatement of the frozen statement), from the
frozen statement `weak_pt` (hypothesis `H_weak_pt`). -/
theorem weak
    (H_weak_pt : ∀ {d : ℕ}, 2 ≤ d → ∀ {lamLo : ℝ}, 0 < lamLo →
      ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∃ K : ℝ, 0 ≤ K ∧ ∀ ε : ℝ, 0 < ε →
        ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∃ C : ℝ, 0 ≤ C ∧
          ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
            HeatTree d lamLo S lam → ∃ c : List α → Finset (List α) → ℝ,
              (∀ I : Cfg S, ind [] I.1 - marg S lam [] =
                ∑ z ∈ S, c z (I.1.erase z) * hD lam z I.1) ∧
              (∀ (I : Cfg S) (k : ℕ), ∑ z ∈ level S k,
                ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c z (I.1.erase z)| ^ b ≤
                  C * (d : ℝ) ^ (b * ε * k)) ∧
              (∀ I : Cfg S, ∀ z ∈ S, |c z (I.1.erase z)| ≤
                C * (d : ℝ) ^ (-(1 - ε) * z.length) *
                  Real.exp (K * ∑ t ∈ range (L * (z.length / L)),
                    thetaInf d S lam (L * (t / L + 1)) (z.take t))))
    {d : ℕ} (hd : 2 ≤ d) {lamLo : ℝ} (hlo : 0 < lamLo) :
    ∃ ρ : ℝ, 2 < ρ ∧ ∀ b : ℝ, 2 ≤ b → b ≤ ρ → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (α : Type) [Fintype α] [DecidableEq α] (S : Finset (List α)) (lam : List α → ℝ),
        HeatTree d lamLo S lam → ∃ c : List α → Finset (List α) → ℝ,
          (∀ I : Cfg S, ind [] I.1 - marg S lam [] =
            ∑ z ∈ S, c z (I.1.erase z) * hD lam z I.1) ∧
          (∀ (I : Cfg S) (k : ℕ), ∑ z ∈ level S k,
            ((d : ℝ)⁻¹) ^ k * |(d : ℝ) ^ k * c z (I.1.erase z)| ^ b ≤
              C * (d : ℝ) ^ (b * ε * k)) := by
  obtain ⟨ρ, hρ, H⟩ := H_weak_pt hd hlo
  refine ⟨ρ, hρ, fun b hb hbρ ε hε => ?_⟩
  obtain ⟨K, -, HK⟩ := H b hb hbρ
  obtain ⟨L₀, HL⟩ := HK ε hε
  obtain ⟨C, hC, HC⟩ := HL L₀ le_rfl
  refine ⟨C, hC, fun α _ _ S lam hT => ?_⟩
  obtain ⟨c, hid, hlev, -⟩ := HC α S lam hT
  exact ⟨c, hid, hlev⟩

end CritFPTAS.SCHeat.N
