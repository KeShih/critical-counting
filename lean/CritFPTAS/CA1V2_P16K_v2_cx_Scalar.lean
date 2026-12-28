import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P16_Moment
import CritFPTAS.CA1V2_P16K_v2_cx_Issue
import CritFPTAS.CA1V2_P16_alt_agy_OptVar
import CritFPTAS.CA1V2_P16_alt_agy_EuMix

/-!
# Scalar calibration before the inputs

Evaluate the profile bounds of OptCount, OptVar and OptDisc at a proposed
radius. This avoids fixing a constant that already depends on the radius
being chosen. Their values at the installed tube are definitionally equal
to the bounds in those estimates. The multiplier four in the tests
allows two successive halvings of the static share of the B26 units.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K.V2CX
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16
open Classical altAgy altAgy.W2 P3acx
open Filter Topology
set_option maxHeartbeats 640000
set_option maxRecDepth 4096
set_option autoImplicit false

namespace Rates
variable {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε)
local notation "τ₀" => (D0.tolerance hd ε h)

def degree (r : ℝ) : ℝ :=
  let s := optTilt hd ε
  let A := (2 : ℝ) ^ d * D0.fibrePrice hd ε ^ 2
  let B := ((d : ℝ) - 1) * |D0.proj5 hd ε|
  let spanK : ℝ := (D0.span d (D0.small hd ε) + 2 * D0.gap d (D0.small hd ε) + 4 : ℕ)
  (4 * A * (1 + B * s / (1 - s) ^ 2)) *
    Real.exp ((D0.small hd ε / 2 + r) * spanK + 2 * r)

def pref (r : ℝ) : ℝ :=
  let g := D0.gap d (D0.small hd ε)
  (1 - optTilt hd ε)⁻¹ * (4 * (d : ℝ) * (1 + (g : ℝ)) ^ 3) *
    Real.exp ((D0.small hd ε / 2 + r) * ((g + 1 : ℕ) : ℝ))

def series (r : ℝ) : ℝ :=
  2 * pref hd ε r * degree hd ε r * (1 - optLRate hd ε)⁻¹ * (1 - optGRate hd ε)⁻¹

def levels (r : ℝ) : ℝ :=
  max (1 + Real.exp (r) * (1 - Real.exp (-((D0.stops hd ε h).δW / 2)))⁻¹)
    (Real.sqrt (altAgyR2.statConst hd ε h))

def pred (r : ℝ) : ℝ := (d : ℝ) * series hd ε r * levels hd ε h r

def kernel (r : ℝ) : ℝ :=
  let g := D0.gap d (D0.small hd ε)
  let spanK := D0.span d (D0.small hd ε) + 2 * g + 4
  let iL := (1 - optLRate hd ε)⁻¹
  let iG := (1 - optGRate hd ε)⁻¹
  degree hd ε r *
    (8 * (spanK : ℝ) * iL * iG +
      4 * iL ^ 2 * iG +
      4 * iL * iG ^ 2 +
      2 * (4 * (g : ℝ) + 1) * iL * iG)

def loss (r : ℝ) : ℝ :=
  ((d : ℝ) - 1) * (d : ℝ) * pref hd ε r * levels hd ε h r *
    kernel hd ε r * Real.sqrt (2 * SCB25.cPiB25 d * (D0.envelope hd ε h + 1))

def factor (r : ℝ) : ℝ := 2 * (pred hd ε h r * r)^2 * (D0.envelope hd ε h + 1)

def Small (r : ℝ) : Prop :=
  r * degree hd ε r ≤ 1/2 ∧
    factor hd ε h r * 4 ≤ (τ₀).ξ / 4 ∧ loss hd ε h r * r * 4 ≤ (τ₀).χ / 16

theorem possible :
    ∃ r, 0 < r ∧ r ≤ capped hd ε h ∧ Small hd ε h r := by
  have hdeg : Continuous (degree hd ε) := by unfold degree; dsimp only; fun_prop
  have hp : Continuous (pref hd ε) := by unfold pref; dsimp only; fun_prop
  have hser : Continuous (series hd ε) := by unfold series; fun_prop
  have hl : Continuous (levels hd ε h) := by unfold levels; fun_prop
  have hpr : Continuous (pred hd ε h) := by unfold pred; fun_prop
  have hk : Continuous (kernel hd ε) := by unfold kernel; dsimp only; fun_prop
  have hdisc : Continuous (loss hd ε h) := by unfold loss; fun_prop
  have hf : Continuous (factor hd ε h) := by unfold factor; fun_prop
  have hξ := (D0.tolerance_pos hd ε h).2.2.2.1
  have hχ := (D0.tolerance_pos hd ε h).1
  have h1 : ∀ᶠ r in 𝓝 (0 : ℝ), r * degree hd ε r < 1/2 :=
    ((continuous_id'.mul hdeg).tendsto 0).eventually (eventually_lt_nhds (by norm_num))
  have h2 : ∀ᶠ r in 𝓝 (0 : ℝ), factor hd ε h r * 4 < (τ₀).ξ / 4 :=
    ((hf.mul continuous_const).tendsto 0).eventually
      (eventually_lt_nhds (by simp [factor]; positivity))
  have h3 : ∀ᶠ r in 𝓝 (0 : ℝ), loss hd ε h r * r * 4 < (τ₀).χ / 16 :=
    (((hdisc.mul continuous_id').mul continuous_const).tendsto 0).eventually
      (eventually_lt_nhds (by simp; positivity))
  have hall : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ r ≤ capped hd ε h ∧ Small hd ε h r := by
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (eventually_lt_nhds
      (feasible hd ε h).1), nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2,
      nhdsWithin_le_nhds h3] with r h0 hr h1 h2 h3
    exact ⟨h0,hr.le,h1.le,h2.le,h3.le⟩
  exact hall.exists

end Rates

/-- Strengthening of T3 only for the version using direct scalar estimates. -/
def T3cx {d : ℕ} (hd : 2 ≤ d) (ε : ℝ) (h : 0 < ε) : Prop :=
  P16K2.T3 hd ε h ∧ Rates.Small hd ε h (D0.tube hd ε h)

section Scalar
variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (eu : Predict.Units hd Q ε h p x)
local notation "L₀" => (plan hd Q ε h)
local notation "H₀" => (D6.Sample L₀ p x)
local notation "A₀" => (D7.Cover L₀ p x)
local notation "E₀" => (scoreEOf hd Q ε h p x eu)
local notation "τ₀" => (D0.tolerance hd ε h)
local notation "W₀" => (Word d x.t)
local notation "r₀" => (D0.tube hd ε h)

/-- This inequality is automatic for the original units and for mixtures
that retain at least a quarter of them. -/
def StaticShare : Prop :=
  ∀ w : W₀, Good x w → ∀ η : H₀, η.1 ∈ indepSets x.P.G x.P.S →
    ∀ a : A₀, scoreE hd Q ε h p x w η a ≤ 4 * E₀ w η a

theorem share_static : StaticShare hd Q ε h p x (euStatic hd Q ε h p x) := by
  intro w _ η _ a
  change scoreE hd Q ε h p x w η a ≤ 4 * scoreE hd Q ε h p x w η a
  linarith only [P4R.scoreE_nonneg hd Q ε h p x w η a]

theorem share_mix (f : Predict.Units hd Q ε h p x)
    (hf : Predict.Nonneg hd Q ε h p x f) {c C : ℝ} (hc : 0 < c) (hC : 0 ≤ C) :
    StaticShare hd Q ε h p x (mixUnits hd ε h Q p x c C (euStatic hd Q ε h p x) f) := by
  intro w _ η _ a
  have ht : scoreE hd Q ε h p x w η a ≤ 2 *
      scoreEOf hd Q ε h p x (mixUnits hd ε h Q p x c C (euStatic hd Q ε h p x) f) w η a :=
    scoreEOf_mix_ge_left hd ε h Q p x hc hC hf w η a
  linarith only [ht,P4R.scoreE_nonneg hd Q ε h p x w η a]

theorem trade {M E c t : ℝ} (hE : 0 ≤ E) (hm : M ≤ 4 * E) (hc : 0 ≤ c) (ht : c * 4 ≤ t) :
    c * M ≤ t * E := by
  exact (mul_le_mul_of_nonneg_left hm hc).trans (by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right ht hE)

theorem predictor_paid (h3 : T3cx hd ε h) (hr : 1 ≤ p.R) (ht : (L₀).block.g + 1 < x.t)
    (hs : StaticShare hd Q ε h p x eu)
    (w : W₀) (hw : Good x w) (η : H₀) (hη : η.1 ∈ indepSets x.P.G x.P.S)
    (a : A₀) {u : U3} (hu : ∀ j, ‖u j‖ ≤ (L₀).K.ρu)
    {z : ℂ} (hz : ‖z‖ ≤ Real.exp (L₀).K.ν) :
    variation (rPred hd Q ε h p x (Score.view hd Q ε h p x η) a u z 0) w ≤
      (τ₀).ξ * E₀ w η a / 4 := by
  have hs' := hs w hw η hη a
  have he : 0 ≤ E₀ w η a := by linarith only [hs', P4R.scoreE_nonneg hd Q ε h p x w η a]
  have hf : 0 ≤ Rates.factor hd ε h r₀ := by
    have := D0.envelope_pos hd ε h
    unfold Rates.factor
    positivity
  rw [mul_div_right_comm]
  exact (variation_rPred_le hd Q ε h p x hr ht w hw.1 η a hu hz 0 h3.2.1).trans
    (trade he hs' hf h3.2.2.1)


/-! ## Reserving a static share of an arbitrary proposal

Normalize the proposal on the conditional spin fibres before sharing.
The reservation costs a quarter of the moment. It requires no extra
moment hypotheses, even on null fibres. -/

private theorem quarter_moment {ι : Type} [Fintype ι] (μ : ι → ℝ) (hμ : ∀ s, 0 ≤ μ s)
    (a b : ι → ℝ) (c B : ℝ)
    (ha : ∑ i, μ i * Real.exp (c * a i) ≤ B)
    (hb : ∑ i, μ i * Real.exp (c * b i) ≤ B) :
    ∑ i, μ i * Real.exp (c * (1/4 * a i + 3/4 * b i)) ≤ B := by
  have hle (i : ι) : μ i * Real.exp (c * (1/4 * a i + 3/4 * b i)) ≤
      1/4 * (μ i * Real.exp (c * a i)) + 3/4 * (μ i * Real.exp (c * b i)) := by
    have hc := convexOn_exp.2 (Set.mem_univ (c * a i)) (Set.mem_univ (c * b i))
      (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num : (0:ℝ) ≤ 3/4) (by norm_num)
    simp only [smul_eq_mul] at hc
    rw [show c * (1/4 * a i + 3/4 * b i) = 1/4 * (c * a i) + 3/4 * (c * b i) by ring]
    exact (mul_le_mul_of_nonneg_left hc (hμ i)).trans_eq (by ring)
  refine (sum_le_sum (s := univ) (fun i _ => hle i)).trans ?_
  rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith only [ha,hb]

def reservedUnits : Predict.Units hd Q ε h p x := fun w a q =>
  1/4 * euStatic hd Q ε h p x w a q + 3/4 * adjust hd Q ε h p x eu w a q

theorem reserved_nonneg : Predict.Nonneg hd Q ε h p x (reservedUnits hd Q ε h p x eu) := by
  intro w a q
  exact add_nonneg (mul_nonneg (by norm_num) (euStatic_nonneg hd Q ε h p x w a q))
    (mul_nonneg (by norm_num) (adjust_nonneg hd Q ε h p x eu w a q))

theorem reserved_paid (ht : 1 ≤ x.t) :
    Paid hd Q ε h p x (reservedUnits hd Q ε h p x eu) := by
  intro w hw τ a
  have hμ := (SCB26.N.jointLaw2_facts hd x.V (D6.Grid L₀ p x) (D7.PS x)
    (D6.hidden x L₀ p).toV2 τ).1.1
  exact quarter_moment _ hμ
    (fun s => Predict.pay hd Q ε h p x (euStatic hd Q ε h p x) w s τ a)
    (fun s => Predict.pay hd Q ε h p x (adjust hd Q ε h p x eu) w s τ a)
    (D0.u7 hd ε h).choose _ (euStatic_paid hd Q ε h p x ht w hw τ a)
    (adjust_paid hd Q ε h p x eu w hw τ a)

theorem reserved_share : StaticShare hd Q ε h p x (reservedUnits hd Q ε h p x eu) := by
  intro w _ η _ a
  refine scoreEOf_mono hd ε h Q p x (f₁ := euStatic hd Q ε h p x)
    (f₂ := reservedUnits hd Q ε h p x eu) (by norm_num : (1:ℝ) ≤ 4) ?_ w η a
  intro w' a' q
  unfold reservedUnits
  linarith only [adjust_nonneg hd Q ε h p x eu w' a' q]

theorem proposal_share (he : Predict.Nonneg hd Q ε h p x eu) (hp : Paid hd Q ε h p x eu)
    (w : W₀) (hw : (x.P.bareRun w).isSome) (η : H₀) (a : A₀) :
    E₀ w η a ≤ 4/3 * scoreEOf hd Q ε h p x (reservedUnits hd Q ε h p x eu) w η a := by
  have hm := scoreEOf_mono hd ε h Q p x (f₁ := adjust hd Q ε h p x eu)
    (f₂ := reservedUnits hd Q ε h p x eu) (by norm_num : (1:ℝ) ≤ 4/3)
    (fun w' a' q => by unfold reservedUnits; linarith only [euStatic_nonneg hd Q ε h p x w' a' q])
    w η a
  have hj : scoreEOf hd Q ε h p x (adjust hd Q ε h p x eu) w η a = E₀ w η a :=
    congrArg (· + D0.obstacle hd ε * (1 + SCB26.rObs x.P x.t w))
      (adjust_view hd Q ε h p x eu he hp w hw a η)
  rwa [hj] at hm

end Scalar
end CritFPTAS.CA1V2J.P16.P16K.V2CX
