import CritFPTAS.GeomG2Defs
import CritFPTAS.SCLevelsN_n6_row

/-!
# GEOM-G2: proof of the node `row_max` (`GeomG2N_row_max`, sorry-free)

Source `proof/geometry.md:25` ("The maximum row sum is at most `C d^{δr}`"): every witness arm is a
strong arm of length `r` (row sum `≤ (d+1)/d`, the sorry-free SC-LEVELS node proof
`SCLevels.N.n6_row_proof`, `SCLevelsN_n6_row.lean:98`), and its endpoint is within `⌊δr + C₀⌋` of at
most `3 d^{⌊δr+C₀⌋}` pivots (`card_pivots_near`). Constant `C = 3 ((d+1)/d) d^{C₀}`.

Reused: `SCLevels.N.n6_row_proof`, `SCLevels.armT`, `GeomG2.{card_witArms_le, card_pivots_near}`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.GeomG2.N

open Finset
open CritFPTAS.SCShort CritFPTAS.GeomG2

/-- Proof of the node `row_max` (`geometry.md:25`). -/
theorem row_max_proof {d : ℕ} (hd : 2 ≤ d) (Cm Cdisp C0 : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        (∀ u, G.degree u ≤ d + 1) → ∀ (v : ℕ → V) (N : ℕ), SCLevels.IsBackbone G v N →
        ∀ (geo : V → V → List V), IsGeoMap G geo → ∀ (δ : ℝ), 0 < δ → ∀ (i r : ℕ),
          rowK G v N d Cm Cdisp C0 geo δ i r ≤ C * (d : ℝ) ^ (δ * r) := by
  classical
  have hd0 : (0 : ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (show 1 ≤ d by omega)
  refine ⟨3 * (((d : ℝ) + 1) / d) * (d : ℝ) ^ C0, by positivity,
    fun V _ _ G _ hdeg v N hbb geo hgeo δ hδ i r => ?_⟩
  obtain ⟨D, hD⟩ : ∃ D : ℕ, D = ⌊δ * r + C0⌋₊ := ⟨_, rfl⟩
  have hDle : (d : ℝ) ^ D ≤ (d : ℝ) ^ C0 * (d : ℝ) ^ (δ * r) := by
    rw [← Real.rpow_natCast, ← Real.rpow_natCast (d : ℝ) C0, ← Real.rpow_add hd0]
    refine Real.rpow_le_rpow_of_exponent_le hd1 ?_
    have h0 : (0 : ℝ) ≤ δ * r + C0 := by positivity
    have := Nat.floor_le h0
    rw [← hD] at this
    linarith
  have hterm : ∀ o ∈ range (N + 1), witMassK G v N d Cm Cdisp C0 geo δ i o r ≤
      ((d : ℝ)⁻¹) ^ r * ((witArms G v geo δ C0 i o r).card : ℝ) := by
    intro o _
    unfold witMassK
    split_ifs
    · exact le_rfl
    · positivity
  have hsum : ∑ o ∈ range (N + 1), ((witArms G v geo δ C0 i o r).card : ℝ) ≤
      ∑ z, (((SCLevels.arms G v i r).filter (fun A => A.getLast? = some z)).card : ℝ) *
        (3 * (d : ℝ) ^ D) := by
    calc ∑ o ∈ range (N + 1), ((witArms G v geo δ C0 i o r).card : ℝ)
        ≤ ∑ o ∈ range (N + 1), ∑ z ∈ univ.filter (fun z => G.edist z (v o) ≤ (D : ℕ∞)),
            (((SCLevels.arms G v i r).filter (fun A => A.getLast? = some z)).card : ℝ) :=
          sum_le_sum fun o _ => by rw [hD]; exact_mod_cast card_witArms_le G
      _ = ∑ z, ∑ o ∈ (range (N + 1)).filter (fun o => G.edist z (v o) ≤ (D : ℕ∞)),
            (((SCLevels.arms G v i r).filter (fun A => A.getLast? = some z)).card : ℝ) := by
          simp only [sum_filter]
          rw [sum_comm]
      _ ≤ _ := by
          refine sum_le_sum fun z _ => ?_
          rw [sum_const, nsmul_eq_mul, mul_comm]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact_mod_cast card_pivots_near G hd hdeg hbb z D
  have hrow := SCLevels.N.n6_row_proof hd V G hdeg v i r
  unfold SCLevels.armT at hrow
  calc rowK G v N d Cm Cdisp C0 geo δ i r
      ≤ ∑ o ∈ range (N + 1), ((d : ℝ)⁻¹) ^ r * ((witArms G v geo δ C0 i o r).card : ℝ) :=
        sum_le_sum hterm
    _ = ((d : ℝ)⁻¹) ^ r * ∑ o ∈ range (N + 1), ((witArms G v geo δ C0 i o r).card : ℝ) := by
        rw [mul_sum]
    _ ≤ ((d : ℝ)⁻¹) ^ r * ∑ z, (((SCLevels.arms G v i r).filter
          (fun A => A.getLast? = some z)).card : ℝ) * (3 * (d : ℝ) ^ D) :=
        mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 3 * (d : ℝ) ^ D * ∑ z, (((SCLevels.arms G v i r).filter
          (fun A => A.getLast? = some z)).card : ℝ) * ((d : ℝ)⁻¹) ^ r := by
        rw [mul_sum, mul_sum]
        exact sum_congr rfl fun z _ => by ring
    _ ≤ 3 * (d : ℝ) ^ D * (((d : ℝ) + 1) / d) :=
        mul_le_mul_of_nonneg_left hrow (by positivity)
    _ ≤ 3 * ((d : ℝ) ^ C0 * (d : ℝ) ^ (δ * r)) * (((d : ℝ) + 1) / d) := by gcongr
    _ = 3 * (((d : ℝ) + 1) / d) * (d : ℝ) ^ C0 * (d : ℝ) ^ (δ * r) := by ring

end CritFPTAS.GeomG2.N
