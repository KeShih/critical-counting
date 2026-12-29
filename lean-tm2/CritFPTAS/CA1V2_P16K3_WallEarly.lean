import CritFPTAS.CA1V2_P16K3_WallPrice

/-! Comparing the primary wall constant with the initial choice. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqWall

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)

theorem early_cost : D0.Wall.cost hd ε h = Cwall hd ε h := rfl

theorem early_cap : D0.Wall.cap hd ε h ≤ wallCap hd ε h := by
  change (2 * (1 + |growth hd ε h|))⁻¹ ≤ (2 * growth hd ε h)⁻¹
  exact (inv_le_inv₀ (by positivity) (mul_pos zero_lt_two (growth_pos hd ε h))).mpr
    (mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      (le_add_of_nonneg_left zero_le_one)) zero_le_two)

end CritFPTAS.CA1V2J.P16.P16K3.ReqWall
end
