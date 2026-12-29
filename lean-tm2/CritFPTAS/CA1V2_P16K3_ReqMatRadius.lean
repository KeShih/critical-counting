import CritFPTAS.CA1V2_P16K3_ReqConstants
import CritFPTAS.CA1V2_P16K3_ReqRoleMeasure
import CritFPTAS.CA1V2_P16K3_TimeGeom
import CritFPTAS.CA1V2_P16K3_ReqRoleCoupon
import CritFPTAS.CA1V2_P16K3_ReqRoleIncomingBound

/-! The unmarked matrix vertices use the same radius as the orbit series.
The fixed root does not contribute a coupon, and the matrix estimate needs
neither an additional forecast energy conversion nor the polynomial factor. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole.MatTail
open Mode
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
local notation "P₀" => (ReqFine.rates hd ε h)
local notation "ν₀" => (D0.tube hd ε h)
local notation "C₀" => (D0.Req.Cgeom hd ε h)
local notation "K₀" => (D0.Time.geomPrice hd ε h)
local notation "B₀" => (ReqFine.C0 hd ε h)

theorem radius :
    ν₀ * ReqSeries.Dstar P₀ ≤ 1/2 ∧
    Coupon.factor * (B₀ * K₀) * ReqSeries.U P₀ * Real.sqrt ν₀ ≤ 1/2 := by
  have hp := ReqFine.rates_ready hd ε h
  have hb := ReqFine.C0_nn hd ε h
  have hr := D0.Time.reqScale_ge hd ε h
  have hg := D0.Req.Cgeom_bound hd ε h hr
  have hk : K₀ ≤ C₀ :=
    (le_mul_of_one_le_right (D0.Time.geomPrice_pos hd ε h).le hr).trans hg.2.1
  have hlo : K₀ ≤ C₀ * ReqLedger.loss (P₀).β :=
    hk.trans (le_mul_of_one_le_right (zero_le_one.trans hg.1) (ReqLedger.loss_ge _))
  have ht : Coupon.factor * (B₀ * K₀) ≤ D0.Req.orbit hd ε h :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlo hb)
      (show 0 ≤ Coupon.factor by unfold Coupon.factor; positivity)
  obtain ⟨hd',hy⟩ := D0.Req.affordable hd ε h hp (incomingC_pos hd ε h)
  exact ⟨hd',(mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ht (ReqSeries.U_pos hp).le) (Real.sqrt_nonneg _)).trans hy⟩

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole.MatTail
end
