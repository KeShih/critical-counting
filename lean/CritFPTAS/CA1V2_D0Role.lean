import CritFPTAS.CA1V2_P16K3_ReqLedger

/-! The radii for the incoming trees and the marked orbits can be
chosen together before the quadrature, the instance or its energy. -/

noncomputable section
namespace CritFPTAS.CA1V2J.D0.Role
open P16.P16K3
set_option autoImplicit false

/-- The mode count includes both incoming sockets and the time offset.
The two geometric estimates share a polynomial loss. -/
def orbit (P : ReqSeries.Rates) (C0 Cgeom : ℝ) : ℝ :=
  (4 * 17^2 * 240) * (C0 * (Cgeom * ReqLedger.loss P.β))

/-- Keep the incoming radius explicitly so that the column estimate
can use it with its original coefficient. -/
def cap (P : ReqSeries.Rates) (χ Cin Cwall growth C0 Cgeom : ℝ) : ℝ :=
  min (ReqSeries.cap P Cin P.σ)
    (ReqLedger.cap P χ Cin Cwall growth (orbit P C0 Cgeom))

variable {P : ReqSeries.Rates} {χ Cin C0 Cgeom : ℝ}

theorem orbit_nn (P : ReqSeries.Rates) (h0 : 0 ≤ C0) (hg : 0 ≤ Cgeom) :
    0 ≤ orbit P C0 Cgeom :=
  mul_nonneg (by norm_num) (mul_nonneg h0
    (mul_nonneg hg (zero_le_one.trans (ReqLedger.loss_ge P.β))))

theorem cap_pos (hp : ReqSeries.Ready P) (hχ : 0 < χ) (hi : 0 < Cin)
    (Cwall growth C0 Cgeom : ℝ) :
    0 < cap P χ Cin Cwall growth C0 Cgeom :=
  lt_min (ReqSeries.cap_pos hp hi hp.hσ)
    (ReqLedger.cap_pos hp hχ Cin Cwall growth (orbit P C0 Cgeom))

theorem cap_le_series (P : ReqSeries.Rates) (χ Cin Cwall growth C0 Cgeom : ℝ) :
    cap P χ Cin Cwall growth C0 Cgeom ≤ ReqSeries.cap P Cin P.σ :=
  min_le_left _ _

theorem cap_le_ledger (P : ReqSeries.Rates) (χ Cin Cwall growth C0 Cgeom : ℝ) :
    cap P χ Cin Cwall growth C0 Cgeom ≤
      ReqLedger.cap P χ Cin Cwall growth (orbit P C0 Cgeom) :=
  min_le_right _ _

end CritFPTAS.CA1V2J.D0.Role
end
