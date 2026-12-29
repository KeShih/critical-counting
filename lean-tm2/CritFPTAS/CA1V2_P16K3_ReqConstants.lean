import CritFPTAS.CA1V2_D0

/-! One multiplier for all required orbits, with the forecast energy
converted back to the energy of the joint units. -/
noncomputable section
namespace CritFPTAS.CA1V2J.D0.Req
open SCB25 P16.P16K3
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4096

variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
local notation "c₀" => (Cgeom hd ε h)
local notation "p₀" => (D0.Fine.rates hd ε h)
local notation "r₀" => (Time.reqScale hd ε h)
local notation "u₀" => (D0.tube hd ε h)
local notation "χ₀" => (KBDTol.χ (tolerance hd ε h))
local notation "a₀" => (Time.geomPrice hd ε h)
local notation "b₀" => (Time.g10Early hd ε h)
local notation "o₀" => (orbit hd ε h)
local notation "z₀" => (D0.Cin hd ε h)
local notation "w₀" => (Cwall hd ε h)
local notation "g₀" => (Wall.growth hd ε h)

theorem Cgeom_bound (hr : 1 ≤ r₀) : 1 ≤ c₀ ∧ a₀*r₀ ≤ c₀ ∧ b₀*r₀ ≤ c₀ := by
  have hn := zero_le_one.trans hr
  exact ⟨one_le_mul_of_one_le_of_one_le (le_max_left _ _) hr,
    mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hn,
    mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hn⟩

theorem orbit_nn (hr : 1 ≤ r₀) (hc : 0 ≤ Fine.C0 hd ε h) : 0 ≤ o₀ :=
  Role.orbit_nn p₀ hc (zero_le_one.trans (Cgeom_bound hd ε h hr).1)

private lemma limits_of_ensured (P : ReqSeries.Rates)
    (χ Cin Cwall growth C0 Cgeom u w g r : ℝ)
    (hs : ReqSeries.Ready P) (hχ : 0 < χ) (hi : 0 < Cin)
    (hu : u ≤ min w (min (ensured (Role.cap P χ Cin Cwall growth C0 Cgeom))
      (min (ensured g) (ensured r)))) :
    u ≤ ReqSeries.cap P Cin P.σ ∧
    u ≤ ReqLedger.cap P χ Cin Cwall growth (Role.orbit P C0 Cgeom) := by
  have hcap := (le_min_iff.mp (le_min_iff.mp hu).2).1
  rw [ensured, if_pos (Role.cap_pos hs hχ hi Cwall growth C0 Cgeom)] at hcap
  unfold Role.cap at hcap
  exact le_min_iff.mp hcap

theorem column_cap (hs : ReqSeries.Ready p₀) (hi : 0 < z₀) :
    u₀ ≤ ReqSeries.cap p₀ z₀ (p₀).σ ∧
    u₀ ≤ ReqLedger.cap p₀ χ₀ z₀ w₀ g₀ o₀ := by
  have hu := tube_le_req hd ε h
  unfold cap ledger at hu
  unfold orbit
  exact limits_of_ensured p₀ χ₀ z₀ w₀ g₀ (Fine.C0 hd ε h) c₀ u₀
    (wallCap hd ε h) (gradesCap hd ε h) (direct hd ε h) hs
    (tolerance_pos hd ε h).1 hi hu

theorem affordable (hs : ReqSeries.Ready p₀) (hi : 0 < z₀) :
    u₀ * ReqSeries.Dstar p₀ ≤ 1/2 ∧ ReqLedger.y p₀ o₀ u₀ ≤ 1/2 := by
  have hq := ReqLedger.budget hs (tolerance_pos hd ε h).1
    (tube_pos hd ε h).le (column_cap hd ε h hs hi).2
  exact ⟨hq.2.1,hq.2.2.2.1⟩

theorem scaled_pow {A B R : ℝ} {n : ℕ} (ha : 0 ≤ A) (hr : 1 ≤ R)
    (hb : A * R ≤ B) (hn : n ≠ 0) :
    A^n * R ≤ B^n :=
  (mul_le_mul_of_nonneg_left (le_self_pow₀ hr hn) (pow_nonneg ha n)).trans
    ((mul_pow A R n).symm.trans_le
      (pow_le_pow_left₀ (mul_nonneg ha (zero_le_one.trans hr)) hb n))

theorem scaled_site {A B R E X : ℝ} {n : ℕ} (ha : 0 ≤ A) (hr : 1 ≤ R)
    (hb : A * R ≤ B) (hn : n ≠ 0) (he : 0 ≤ E) :
    (A^n * X)^2 * (R * E) ≤ (B^n * X)^2 * E := by
  have hs := scaled_pow ha hr hb hn
  have hp := mul_nonneg (pow_nonneg ha n) (zero_le_one.trans hr)
  have hs' := pow_le_pow_left₀ hp hs 2
  have ht := mul_le_mul_of_nonneg_left (le_self_pow₀ hr (by decide : 2 ≠ 0))
    (sq_nonneg (A^n))
  rw [mul_pow] at hs'
  rw [mul_pow,mul_pow (B^n),← mul_assoc,mul_right_comm ((A^n)^2)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (ht.trans hs') (sq_nonneg X)) he

theorem scaled_pair {A B R E X Y : ℝ} {n : ℕ} (ha : 0 ≤ A) (hr : 1 ≤ R)
    (hb : A * R ≤ B) (hn : n ≠ 0) (he : 0 ≤ E) (hx : 0 ≤ X) (hy : 0 ≤ Y) :
    A^n * X * Y * (R * E) ≤ B^n * X * Y * E := by
  rw [← mul_assoc,mul_right_comm (A^n * X),mul_right_comm (A^n)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (scaled_pow ha hr hb hn) hx) hy) he

theorem marked_rates (hs : ReqSeries.Ready p₀) (hi : 0 < z₀) (hc : 0 ≤ o₀)
    {E : ℝ} (he : 0 ≤ E) :
    (let t := Real.exp (p₀).σ - 1
     (4 + 2*t^2) * (ReqLedger.Xload p₀ o₀ u₀ E / t^2 +
       ReqLedger.Ywall w₀ u₀ E / (p₀).σ / t) + ReqLedger.Ywall w₀ u₀ E ≤ χ₀ * E / 64) ∧
    4 * ReqLedger.y p₀ o₀ u₀ * E ≤ χ₀ * E / 8 ∧
    ReqLedger.Xload p₀ o₀ u₀ E ≤ χ₀ * E / 2 :=
  ReqLedger.grouped_cost hs (tolerance_pos hd ε h).1 hc
    (tube_pos hd ε h).le (column_cap hd ε h hs hi).2 he

end CritFPTAS.CA1V2J.D0.Req
end
