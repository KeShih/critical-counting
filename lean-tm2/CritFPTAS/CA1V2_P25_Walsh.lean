import CritFPTAS.CA1V2_P25_Series
import CritFPTAS.CA1V2_P25_Analytic

/-!
# CA-1 v2, P25. Removing the Walsh remainder

The number of Walsh labels depends on the full instance. Each summand
vanishes through the private horizon before averaging, including on
inputs where an emission or a sign had probability zero.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P25
open AH ReadoutAsm CA2 SC.Phi Finset Series
set_option maxHeartbeats 220000
set_option maxRecDepth 4096
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)
local notation "N₀" => (H p x)

theorem remainder_vanishes (η : Ω L₀ p x) (a : D8.Request x) (B : D8.Mask d) :
    Vanishes N₀ (D8.remainder L₀ p x η a B) :=
  Series.tail _ (Regularity.change_at p x hd Q ε h η a B)

theorem response_vanishes (η : Ω L₀ p x) (a : D8.Request x) (D : D8.Labels x) :
    Vanishes N₀ (D8.response L₀ p x η a D) := by
  unfold D8.response
  exact Vanishes.sum _ (fun B v =>
    (D8.stoppedProb L₀ x a D B : ℂ) * D8.remainder L₀ p x η a B v)
    fun B _ => (remainder_vanishes hd Q ε h p x η a B).smul _

theorem high_vanishes (η : Ω L₀ p x) (a : D8.Request x) : Vanishes N₀ (D8.high L₀ p x η a) := by
  let U : D8.Labels x := univ
  let R := fun A D : D8.Labels x => fun v =>
    (-1 : ℂ) ^ (A ∩ D).card * D8.response L₀ p x η a D v
  let W := fun A => D8.read L₀ p x η (D8.address L₀ x a (D5.walsh x A))
  let M := (2 : ℂ)^U.card
  change Vanishes N₀ (fun v => ∑ A ∈ U.powerset, W A * ((∑ D ∈ U.powerset, R A D v) / M))
  simp only [div_eq_inv_mul]
  refine Vanishes.sum _ (fun A v => W A * (M⁻¹ * ∑ D ∈ U.powerset, R A D v)) ?_
  intro A _
  have hv : Vanishes N₀ (fun v => ∑ D ∈ U.powerset, R A D v) :=
    Vanishes.sum _ (R A) fun D _ => (response_vanishes hd Q ε h p x η a D).smul _
  exact (hv.smul _).smul _

/-- All entries of the low-order polynomial before evaluating the Taylor variable. -/
def lowEntry (η : Ω L₀ p x) (a : D8.Request x) (b : ℕ) : ℂ :=
  ∑ A ∈ (D8.roots L₀ x a).powerset,
    D8.difference L₀ p x η a A b * D8.testProduct L₀ p x η a A b

private theorem low_eq (η : Ω L₀ p x) (a : D8.Request x) :
    D8.low L₀ p x η a = fun v => ∑ b ∈ range (N₀ + 1), lowEntry hd Q ε h p x η a b * v^b := by
  funext v
  refine sum_congr rfl fun b _ => ?_
  exact mul_comm _ _

theorem low_analytic (η : Ω L₀ p x) (a : D8.Request x) : AnalyticAt ℂ (D8.low L₀ p x η a) 0 := by
  rw [low_eq]
  exact Series.polynomial _ _

theorem deformation_analytic (η : Ω L₀ p x) (a : D8.Request x) : AnalyticAt ℂ (D8.deformation L₀ p x η a) 0 := by
  unfold D8.deformation
  dsimp only
  split
  · exact (low_analytic hd Q ε h p x η a).add (high_vanishes hd Q ε h p x η a).1
  · exact analyticAt_const

theorem deformation_le (η : Ω L₀ p x) (a : D8.Request x) (r : ℝ) (hr : 0 ≤ r) :
    Series.mass N₀ r (D8.deformation L₀ p x η a) ≤
      ∑ b ∈ range (N₀+1), ‖lowEntry hd Q ε h p x η a b‖ * r^b := by
  unfold D8.deformation
  dsimp only
  split
  · rw [plus_tail _ _ (low_analytic hd Q ε h p x η a) (high_vanishes hd Q ε h p x η a),
      low_eq,Series.mass]
    exact le_of_eq (sum_congr rfl fun b hb => by
      rw [Series.extract _ _ (Nat.lt_succ_iff.mp (mem_range.mp hb))])
  · rw [fixed,norm_zero]
    exact sum_nonneg fun _ _ => by positivity

theorem row_analytic (η : Ω L₀ p x) (w : Word d x.t) (I : IRec2 d) (q : D4.Inc d) :
    AnalyticAt ℂ (D8.row L₀ p x w η I q) 0 := by
  unfold D8.row
  split
  · exact analyticAt_const
  · refine analyticAt_const.mul ?_
    split
    · exact deformation_analytic hd Q ε h p x η _
    · exact analyticAt_const

end CritFPTAS.CA1V2J.P25
end
