import CritFPTAS.CA1V2_P16K3_StopSum

/-! High U4 levels for an unnamed directional stop, including the successor
multiplier. The bound can be used on any subset of the available levels.
Time markers are chosen before selecting the row, the gap or its levels. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Stop
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi ConcreteD SCLevels SCLevelsN1518
open altAgy altAgy.ShiftedN15 altAgyR2
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4096

def issuerTime {d t : ℕ} : D6.Index d t → Fin (t+1)
  | .inl u => u.1
  | .inr v => v.1

def atLevel {d : ℕ} (q : D4.Inc d) (g r : ℕ) : D4.Inc d :=
  ({q.1 with term := .u4E g r}, q.2)

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)
variable (η : D6.Sample (plan hd Q ε h) p x)
local notation "s₀" => (D6.Draw.status (D6.observed x L₀ p η))
local notation "X₀" => (shSys hd Q ε h x 0 x.t w s₀)
local notation "A₀" => (D6.actual x w L₀ s₀)
local notation "ι₀" => (StopsSrc.ι (auxSrc hd Q ε h x w s₀))
local notation "κ₀" => (κ_sh_in hd)
local notation "κ₁" => (κ₁_sh hd)
local notation "N₀" => (Nst_sh hd ε)
local notation "K₀" => (SCStops.cKap κ₀ κ₁)
local notation "f₀" => (fun k : ι₀ => issuerTime (Subtype.val k))
variable (α : ℝ)

def timeMarker : Fin (x.t+1) → ℝ :=
  siteBound f₀ (highCharge hd Q ε h p x w η) α

local notation "H₁" => (timeMarker hd Q ε h p x w η α)

theorem timeMarker_pos (hα : 0 < α) (j : Fin (x.t+1)) : 0 < H₁ j :=
  charge_pos hd Q ε h p x w η f₀ α hα j

theorem timeMarker_sq (hδ : D0.markLoss hd ≤ δcapSh hd) (a : D7.Cover L₀ p x) :
    ∑ j, H₁ j ^ 2 ≤ α ^ 2 * (1 + C_stopHi hd ε h hδ) * scoreEFull hd Q ε h p x hδ w η a :=
  charge_sum hd Q ε h p x w η f₀ α hδ a

variable (I : IRec2 d) (q : D4.Inc d) (j : Fin (x.t+1)) (k : Fin d)
local notation "g₀" => (D5.stopGap I.base (RowD.pos (Prod.fst q)))
local notation "N₁" => (SCStops.Ng (M_sh hd) N₀ g₀)
local notation "i₁" => (Sum.inr (j,k) : D6.Index d x.t)
local notation "R₀" => (LvRows.R (RowRep.F A₀) i₁)
local notation "C₀" => (C_u6 hd ε h * thetaR2 hd ε ^ g₀)

lemma index_time (hn : q.2.nm = none) (hj : q.1.pos = j.val) (hk : q.1.slot = some k.val)
    (g r : ℕ) : D6.index x I (atLevel q g r) = some i₁ := by
  unfold D6.index D6.atFin
  simp [atLevel, hn, hj, hk, j.isLt, k.isLt]

lemma directional_mem (hr : 0 < R₀) : i₁ ∈ rowsL (D6.auxiliary x w L₀ s₀) := by
  have hwgt : D6.weight x w i₁ (some (j.val,k)) ≠ 1 := by
    intro h1
    change 0 < SCTransport.rIdx d (D6.weight x w i₁ (some (j.val,k))) at hr
    simp [h1,SCTransport.rIdx] at hr
  exact mem_filter.mpr ⟨by simp [rowsV,Idx13.valid,Idx13.len],decide_eq_false hwgt⟩

lemma fixed_eq (hc : q.1.ch = .stop) (hn : q.2.nm = none) (hj : q.1.pos = j.val)
    (hk : q.1.slot = some k.val) (hi : i₁ ∈ rowsL (D6.auxiliary x w L₀ s₀)) (r : ℕ) (hr : r < R₀) :
    unitFixedRow L₀ p x w hd η (I, atLevel q g₀ r) =
      D8.multiplier x w q * correction hd Q ε h p x w η ⟨i₁,hi⟩ I q.1 r := by
  have hu := row_u4 hd Q ε h p x w η ⟨i₁,hi⟩ I (atLevel q g₀ r).1 hc (g := g₀) (r := r) rfl
  rw [if_pos ⟨rfl,hr⟩] at hu
  have he : correction hd Q ε h p x w η ⟨i₁,hi⟩ I (atLevel q g₀ r).1 r =
      correction hd Q ε h p x w η ⟨i₁,hi⟩ I q.1 r := by
    simp only [correction, atLevel, unitAtDepth, hc]
  rw [he] at hu
  simp only [unitFixedRow, index_time x I q j k hn hj hk, hu]
  rfl

theorem fixed_sum (hα : 0 < α) (hδ : D0.markLoss hd ≤ δcapSh hd)
    (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome) (hs : SampleGood hd Q ε h p x η)
    (hc : q.1.ch = .stop) (hn : q.2.nm = none) (hj : q.1.pos = j.val)
    (hk : q.1.slot = some k.val) (hg : 1 ≤ g₀) (hgt : g₀ ≤ x.t+1)
    (S : Finset ℕ) (hS : S ⊆ Ico N₁ R₀) :
    α * (∑ r ∈ S, Real.exp (κ₀ * r) * ‖unitFixedRow L₀ p x w hd η (I,atLevel q g₀ r)‖) ≤
      ‖D8.multiplier x w q‖ * (C₀ * K₀ * H₁ j) := by
  by_cases hS0 : S = ∅
  · rw [hS0, sum_empty, mul_zero]
    exact mul_nonneg (norm_nonneg _) (mul_nonneg (mul_nonneg
      (mul_nonneg (C_u6_nonneg hd ε h) (pow_nonneg (thetaR2_pos hd ε).le _))
      (SCStops.cKap_nonneg _ _)) (timeMarker_pos hd Q ε h p x w η α hα j).le)
  obtain ⟨r₁,hr₁⟩ := nonempty_iff_ne_empty.mpr hS0
  have hi := directional_mem hd Q ε h p x w η j k
    (lt_of_le_of_lt (Nat.zero_le _) (mem_Ico.mp (hS hr₁)).2)
  let i : ι₀ := ⟨i₁,hi⟩
  let E := correction hd Q ε h p x w η i I q.1
  have hs' := sum_high_marker hd Q ε h p x w η i I q.1 f₀ α hα.le hδ ht hw hs
    (a := (j.val,k)) rfl rfl hc hg hgt
  rw [show i.1.len = 0 from rfl, Nat.cast_zero, mul_zero, zero_div, Real.exp_zero, one_mul] at hs'
  have hh : α * (∑ r ∈ S, Real.exp (κ₀ * r) * ‖E r‖) ≤ C₀ * K₀ * H₁ j :=
    (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hS
      (fun r _ _ => mul_nonneg (Real.exp_pos _).le (norm_nonneg (E r)))) hα.le).trans hs'
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hh (norm_nonneg _))
  rw [mul_left_comm ‖D8.multiplier x w q‖]
  apply congrArg (α * ·)
  rw [mul_sum]
  refine sum_congr rfl fun r hr => ?_
  rw [fixed_eq hd Q ε h p x w η I q j k hc hn hj hk hi r (mem_Ico.mp (hS hr)).2,
    norm_mul]
  exact mul_left_comm _ _ _

end CritFPTAS.CA1V2J.P16.P16K3.Stop
end
