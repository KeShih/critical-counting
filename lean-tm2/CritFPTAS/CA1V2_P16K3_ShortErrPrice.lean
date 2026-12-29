import CritFPTAS.CA1V2_P16_alt_agy_OptShortGeom
import CritFPTAS.CA1V2_P16K3_MarkerScale

/-! Identifying the short-return prices before selecting the tube. The
geometric bound and both level witnesses are projections of the same
existential statements on either side of each identity. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ShortErrPrice
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)

theorem shParam_eq : altAgy.shParam hd ε = D0.ShortErr.shParam hd ε := rfl

theorem pairCost_eq : altAgy.C_shPair hd ε = D0.ShortErr.pairCost hd ε := rfl

theorem loopSq_eq : altAgy.C_shLoopSq hd ε = D0.ShortErr.loopSq hd ε := rfl

theorem markerCoef_eq : MarkerScale.coef hd ε h = D0.ShortErr.markerCoef hd ε h := rfl

theorem markerRate_eq : MarkerScale.rate hd ε h = D0.ShortErr.markerRate hd ε h := rfl

theorem loopSq_nonneg : 0 ≤ D0.ShortErr.loopSq hd ε :=
  altAgy.C_shLoopSq_nonneg hd ε

theorem markerCoef_pos : 0 < D0.ShortErr.markerCoef hd ε h := MarkerScale.coef_pos hd ε h

theorem markerRate_pos : 0 < D0.ShortErr.markerRate hd ε h := MarkerScale.rate_pos hd ε h

end CritFPTAS.CA1V2J.P16.P16K3.ShortErrPrice
