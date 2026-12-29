import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D0

/-!
# CA-1 v2, P0. Uniform prices for the D0 plan

The seven fields of `Prices` (CA1V2JSelected.lean:29–36) use the same path
family and the same RD14 witnesses as the readout constants in D0.
-/

namespace CritFPTAS.CA1V2J
open AH CA2

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)

theorem ok_proof : (plan hd Q ε h).K.Ok :=
  D0.readout_ok hd ε h

/-- Both loss allocations use the late loss of D0, as in CA1V2JA.lean:883–887. -/
theorem budget_proof : Budget ε (plan hd Q ε h) := by
  have hgap : 1 ≤ D0.gap d (D0.small hd ε) :=
    le_trans (by decide : 1 ≤ 6) (le_max_left _ _)
  have hcharge : 1 ≤ D0.contour hd ε := by
    unfold D0.contour
    exact Nat.le_add_left 1 _
  have hsmall := D0.small_pos hd h
  have hle := D0.small_le hd h
  exact ⟨hgap, hcharge, le_rfl, hsmall, hle, hsmall, hle,
    D0.tagPrice_pos hd (D0.small hd ε), D0.beta_pos hd h,
    le_trans (by decide : 1 ≤ 4) (D0.stopSlope_ge hd), D0.attenuation_bounds hd ε h⟩

theorem tag_proof :
    (plan hd Q ε h).block.ε0 = (plan hd Q ε h).lossTag / (2 * (plan hd Q ε h).Ctag) :=
  rfl

theorem z_proof : SCTransport.IsPathCost d (Z hd Q ε h) :=
  D0.path_cost hd ε

theorem geo_proof : 0 ≤ Cg hd Q ε h :=
  D0.geo_nonneg hd ε

theorem stat_proof : 0 ≤ C18 hd Q ε h :=
  D0.stat_nonneg hd ε

theorem rate_proof :
    Rate d (Z hd Q ε h) (plan hd Q ε h).trialBase (plan hd Q ε h).stepRadius
      (plan hd Q ε h).multiplicity (Cg hd Q ε h) (C18 hd Q ε h)
      (plan hd Q ε h).K.B10 (plan hd Q ε h).K.C10 :=
  (D0.requests hd ε).choose_spec.choose_spec

end CritFPTAS.CA1V2J
