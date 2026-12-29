import CritFPTAS.CA1V2_P16K3_ReqConstants
import CritFPTAS.CA1V2_P16K3_ReqRoleMeasure
import CritFPTAS.CA1V2_P16K3_ReqDarkDirect
import CritFPTAS.CA1V2_P16K3_ReqDarkFore
import CritFPTAS.CA1V2_P16K3_ReqArmSelect

/-! Identify the four costs in the direct estimate with the constants
chosen before the quadrature. The scalar arm uses the smaller decay
parameter and the actual menu of terminal incidences. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqDark
open ReqRead.Kernel
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
local notation "s₀" => (D0.small hd ε)
local notation "σ₀" => (s₀ / 65536)
local notation "ν₀" => (D0.tube hd ε h)
local notation "g₀" => (altAgyR2.CgZ4 hd ε)
local notation "p₀" => (ReqFine.rates hd ε h)
local notation "K₀" => (Real.exp (3*s₀ + 24*σ₀*g₀) * ReqWord.pref hd ε σ₀ *
  D0.Time.extPrice d * armMenuBase hd ε h * D0.Req.Cgeom hd ε h)

theorem arm_ready : ReqSeries.Ready { p₀ with β := s₀ / 16 } := by
  have hp := ReqFine.rates_ready hd ε h
  have hs := D0.small_pos hd h
  refine ⟨hp.hs,hp.hσ,div_pos hs (by norm_num),hp.hθ,hp.hD,hp.small,?_,hp.cont⟩
  change 4 * σ₀ ≤ s₀ / 16
  linarith only [hs]

theorem arm_menu_eq : D0.Req.armMenu hd ε = armMenuBase hd ε h := rfl

theorem armK_eq : D0.Req.armK hd ε h = K₀ := rfl

theorem armK_nn : 0 ≤ D0.Req.armK hd ε h := by
  have hg := zero_le_one.trans (D0.Req.Cgeom_bound hd ε h (D0.Time.reqScale_ge hd ε h)).1
  have he : 0 ≤ D0.Time.extPrice d := by unfold D0.Time.extPrice; positivity
  rw [armK_eq]
  exact mul_nonneg (mul_nonneg (mul_nonneg
    (mul_nonneg (Real.exp_pos _).le (pref_nn hd ε h)) he) (armMenuBase_nn hd ε h)) hg

theorem arm_nn : 0 ≤ D0.Req.arm hd ε h :=
  mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) (armK_nn hd ε h))
    (ReqSeries.U_pos (arm_ready hd ε h)).le)

private theorem early_C0 : D0.Fine.C0 hd ε h = ReqFine.C0 hd ε h := rfl

theorem stop_nn :
    0 ≤ 4 * D0.Req.orbit hd ε h * ReqSeries.U p₀ / stopChange hd ε h := by
  have hc := (ReqFine.C0_nn hd ε h).trans_eq (early_C0 hd ε h).symm
  have ho := D0.Req.orbit_nn hd ε h (D0.Time.reqScale_ge hd ε h) hc
  have hu := (ReqSeries.U_pos (ReqFine.rates_ready hd ε h)).le
  have h4 : (0 : ℝ) ≤ 4 := by norm_num
  exact div_nonneg (mul_nonneg (mul_nonneg h4 ho) hu) (stopChange_nn hd ε h)

/-- Every factor here depends only on the degree and the accuracy. -/
def actualRates : Factors where
  stop := 4 * D0.Req.orbit hd ε h * ReqSeries.U p₀ / stopChange hd ε h
  fore := forePrice hd ε h
  mat := 1 * gradesPrice hd ε h
  arm := D0.Req.arm hd ε h
  stop_nn := stop_nn hd ε h
  fore_nn := forePrice_nn hd ε h
  mat_nn := mul_nonneg zero_le_one (gradesPrice_nn hd ε h)
  arm_nn := arm_nn hd ε h

local notation "A₀" => (actualRates hd ε h)

theorem actual_arm :
    (A₀).arm = 4 * ((4 * 17^2 * 240) * K₀ * ReqSeries.U { p₀ with β := s₀ / 16 }) := rfl

theorem column_eq : D0.Req.column hd ε h = ReqRead.Kernel.total hd ε h * d := rfl

theorem linear_eq : D0.Req.linear hd ε h = linear hd ε h A₀ := rfl

theorem mixed_eq : D0.Req.mixed hd ε h = mixed hd ε h A₀ := rfl

theorem direct_eq : D0.Req.direct hd ε h = directCap hd ε h A₀ := rfl

theorem grades_eq : D0.Req.gradesCap hd ε h = gradesCap hd ε h := rfl

private theorem extract_caps (a b u g k g' k' : ℝ)
    (eg : g = g') (ek : k = k')
    (hu : u ≤ min a (min b (min (D0.Req.ensured g) (D0.Req.ensured k))))
    (hg : 0 < g') (hk : 0 < k') : u ≤ g' ∧ u ≤ k' := by
  subst g k
  simp only [D0.Req.ensured, if_pos hg, if_pos hk, le_min_iff] at hu
  exact hu.2.2

attribute [local irreducible] D0.tube D0.Req.wallCap D0.Req.ensured D0.Req.gradesCap
  D0.Req.direct D0.Req.ledger gradesCap directCap actualRates in
private theorem tube_le_both :
    ν₀ ≤ gradesCap hd ε h ∧ ν₀ ≤ directCap hd ε h A₀ := by
  have hu := D0.tube_le_req hd ε h
  unfold D0.Req.cap at hu
  exact extract_caps (D0.Req.wallCap hd ε h) (D0.Req.ensured (D0.Req.ledger hd ε h))
    ν₀ (D0.Req.gradesCap hd ε h) (D0.Req.direct hd ε h)
    (gradesCap hd ε h) (directCap hd ε h A₀) (grades_eq hd ε h) (direct_eq hd ε h)
    hu (gradesCap_pos hd ε h) (directCap_pos hd ε h A₀)

theorem tube_le_grades : ν₀ ≤ gradesCap hd ε h :=
  (tube_le_both hd ε h).1

theorem tube_le_direct : ν₀ ≤ directCap hd ε h A₀ :=
  (tube_le_both hd ε h).2

end CritFPTAS.CA1V2J.P16.P16K3.ReqDark
end
