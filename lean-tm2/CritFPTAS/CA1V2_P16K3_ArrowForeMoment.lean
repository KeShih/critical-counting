import CritFPTAS.CA1V2_P16K3_ArrowForeBase

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow.ForeBound
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K P16K.P3acx NormCX Multi.Signal
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
local notation "L₀" => (plan hd Q ε h)
local notation "χ₀" => (SCB25.KBDTol.χ (D0.tolerance hd ε h))
local notation "ν₀" => (D0.tube hd ε h)
local notation "E₀" => (scoreEOf hd Q ε h p x
  (Stop.jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd)) w η a)
local notation "D₀" => (Multi.Signal.divisor hd Q ε h p x w η)
local notation "T₀" => (Multi.Signal.forecast hd Q ε h p x w η)
local notation "P₀" => (PredSq.profile hd Q ε h p x w η)
local notation "N₀" => ((d : ℝ) * D0.forecastN16 hd ε h)
local notation "F₀" => (LinkForm.terminalF hd Q ε h p x w η)

local notation "V₀" => (V hd Q ε h p x w η)

private theorem division {T D χ : ℝ} (ht : 0 ≤ T) (hdv : 0 < D) (hχ : 0 < χ)
    (h₂ : χ / 4096 * T ≤ D ^ 2) :
    (T / D)^2 ≤ 4096 / χ * T := by
  rw [div_pow, div_le_iff₀ (pow_pos hdv _)]
  calc
    _ = 4096 / χ * T * (χ / 4096 * T) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ (by positivity)

private theorem pair_le (x y z u : ℝ) : (x * y + z * u)^2 ≤
    2 * x^2 * y^2 + 2 * (z^2 * u^2) := by
  nlinarith only [sq_nonneg (x * y - z * u)]

private theorem divided_sq (i : Fin (x.t+1)) :
    (T₀ i / D₀ i)^2 ≤ 4096 / χ₀ * T₀ i := by
  have hp := signal_pos hd Q ε h p x w η i
  have hdv := divisor_pos hd Q ε h p x w η i
  have ht := forecast_nn hd Q ε h p x w η i
  have hχ := (D0.tolerance_pos hd ε h).1
  have h₁ : Real.sqrt (χ₀ / 4096 * T₀ i) ≤ Multi.Signal.signal hd Q ε h p x w η i :=
    le_add_of_nonneg_left (div_nonneg (Multi.issued_pos hd Q ε h p x w η i).le (by norm_num))
  have h₂ : χ₀ / 4096 * T₀ i ≤ D₀ i ^ 2 := by
    rw [← Real.sq_sqrt (by positivity : 0 ≤ χ₀ / 4096 * T₀ i)]
    refine pow_le_pow_left₀ (Real.sqrt_nonneg _) (h₁.trans ?_) _
    exact le_mul_of_one_le_right hp.le (Real.one_le_sqrt.mpr
      (le_add_of_nonneg_right (sq_nonneg _)))
  exact division ht hdv hχ h₂

private theorem V_sq (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome) (j : Fin x.t) :
    V₀ j ^ 2 ≤ 2 * N₀ ^ 2 * P₀ j ^ 2 +
      (2 * Real.exp (2 * 1) * (4096 / χ₀)) * T₀ j.castSucc := by
  refine (pow_le_pow_left₀ (V_nn hd Q ε h p x w η j)
    (V_le hd Q ε h p x w η ht hw j) 2).trans ?_
  have hu : Real.exp ν₀ ^ 2 ≤ Real.exp (2 * 1) := by
    rw [sq, ← Real.exp_add, Real.exp_le_exp]
    have hv : ν₀ ≤ 1 := (D0.tube_le_forecastCap hd ε h).trans (min_le_left _ _)
    linarith only [hv]
  let U := T₀ j.castSucc / D₀ j.castSucc
  calc
    _ ≤ 2 * N₀ ^ 2 * P₀ j ^ 2 + 2 * (Real.exp ν₀ ^ 2 * U ^ 2) := by
      change (N₀ * P₀ j + Real.exp ν₀ * U) ^ 2 ≤ _
      exact pair_le _ _ _ _
    _ ≤ 2 * N₀ ^ 2 * P₀ j ^ 2 +
        2 * (Real.exp (2 * 1) * (4096 / χ₀ * T₀ j.castSucc)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (mul_le_mul hu (divided_sq hd Q ε h p x w η _) (sq_nonneg _) (Real.exp_pos _).le)
        (by norm_num))
    _ = _ := by ring

theorem moment (ht : 1 ≤ x.t) (hw : (x.P.bareRun w).isSome) :
    ∑ j : Fin x.t, V₀ j ^ 2 ≤ D0.Time.foreSq hd ε h * E₀ := by
  have hχ := (D0.tolerance_pos hd ε h).1
  have hf : ∑ j : Fin x.t, T₀ j.castSucc ≤ 2 * E₀ := by
    have hfull := forecast_sum hd Q ε h p x w η a hw
    rw [Fin.sum_univ_castSucc] at hfull
    exact (le_add_of_nonneg_right (forecast_nn hd Q ε h p x w η _)).trans hfull
  have hp : ∑ j : Fin x.t, P₀ j ^ 2 ≤ 2 * (D0.envelope hd ε h + 1) * (2 * E₀) :=
    (PredSq.profile_sq hd Q ε h p x w η a ht hw).trans (mul_le_mul_of_nonneg_left
      (Stop.static_le_jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd) w η a)
      (by have := D0.envelope_pos hd ε h; positivity))
  refine (sum_le_sum fun j _ => V_sq hd Q ε h p x w η ht hw j).trans ?_
  rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left hp (by positivity : 0 ≤ 2 * N₀ ^ 2))
    (mul_le_mul_of_nonneg_left hf
      (by positivity : 0 ≤ 2 * Real.exp (2 * 1) * (4096 / χ₀)))).trans_eq ?_
  unfold D0.Time.foreSq
  ring

end CritFPTAS.CA1V2J.P16.P16K3.Arrow.ForeBound
