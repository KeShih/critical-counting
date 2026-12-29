import CritFPTAS.ReadoutAsm4Defs
import CritFPTAS.RD4V4N_phi_reg
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Proof of `hol_model4` (`ReadoutAsm4N_hol_model4`)

Reuses `RD4V4.phi_reg_proof`; differentiation under the integral follows `RD4LN_taylor_int.lean:21–120`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.ReadoutAsm4.N

open Finset MeasureTheory CritFPTAS.SC.Phi CritFPTAS.AH CritFPTAS.ReadoutAsm CritFPTAS.ReadoutAsm4
open Filter Metric
open scoped Topology

private lemma norm_deriv_le_cauchy_local {f : ℂ → ℂ} {r M : ℝ}
    (hd : DifferentiableOn ℂ f (ball 0 r))
    (hb : ∀ v ∈ ball (0 : ℂ) r, ‖f v‖ ≤ M)
    {v : ℂ} (hv : v ∈ ball (0 : ℂ) r) {z : ℂ}
    (hz : z ∈ ball v ((r - ‖v‖) / 2)) :
    ‖deriv f z‖ ≤ M / ((r - ‖v‖) / 4) := by
  have hvNorm : ‖v‖ < r := by rwa [mem_ball_zero_iff] at hv
  have hδ : 0 < r - ‖v‖ := sub_pos.mpr hvNorm
  have hz' : ‖z - v‖ < (r - ‖v‖) / 2 := by rwa [mem_ball, dist_eq_norm] at hz
  have hsub : closedBall z ((r - ‖v‖) / 4) ⊆ ball (0 : ℂ) r := by
    intro x hx
    rw [mem_ball_zero_iff]
    rw [mem_closedBall, dist_eq_norm] at hx
    calc
      ‖x‖ = ‖(x - z) + (z - v) + v‖ := by ring_nf
      _ ≤ ‖(x - z) + (z - v)‖ + ‖v‖ := norm_add_le _ _
      _ ≤ (‖x - z‖ + ‖z - v‖) + ‖v‖ := add_le_add_left (norm_add_le _ _) _
      _ < ((r - ‖v‖) / 4 + (r - ‖v‖) / 2) + ‖v‖ := by
        exact add_lt_add_left (add_lt_add_of_le_of_lt hx hz') ‖v‖
      _ < r := by linarith
  have hdiff : DiffContOnCl ℂ f (ball z ((r - ‖v‖) / 4)) :=
    (hd.mono (closure_ball_subset_closedBall.trans hsub)).diffContOnCl
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (by positivity) hdiff
    (fun x hx => hb x (hsub (sphere_subset_closedBall hx)))

private lemma aestronglyMeasurable_deriv_of_ball_local {Ω : Type} [MeasurableSpace Ω]
    {μ : Measure Ω} {F : Ω → ℂ → ℂ} {r : ℝ}
    (hd : ∀ ω, DifferentiableOn ℂ (F ω) (ball 0 r))
    (hm : ∀ v ∈ ball (0 : ℂ) r, AEStronglyMeasurable (fun ω => F ω v) μ)
    {v : ℂ} (hv : v ∈ ball (0 : ℂ) r) :
    AEStronglyMeasurable (fun ω => deriv (F ω) v) μ := by
  have hvNorm : ‖v‖ < r := by rwa [mem_ball_zero_iff] at hv
  have hδ : 0 < r - ‖v‖ := sub_pos.mpr hvNorm
  let h : ℕ → ℂ := fun n => ((((r - ‖v‖) / 4) * (1 / ((n : ℝ) + 1)) : ℝ) : ℂ)
  have hh_pos : ∀ n : ℕ, 0 < (r - ‖v‖) / 4 * (1 / ((n : ℝ) + 1)) := fun n => by positivity
  have hh_ne : ∀ n : ℕ, h n ≠ 0 := fun n => Complex.ofReal_ne_zero.mpr (hh_pos n).ne'
  have hh_mem : ∀ n : ℕ, v + h n ∈ ball (0 : ℂ) r := by
    intro n
    rw [mem_ball_zero_iff]
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    have hnorm : ‖h n‖ = (r - ‖v‖) / 4 * (1 / ((n : ℝ) + 1)) := by
      rw [Complex.norm_real, Real.norm_of_nonneg (hh_pos n).le]
    calc
      ‖v + h n‖ ≤ ‖v‖ + ‖h n‖ := norm_add_le _ _
      _ ≤ ‖v‖ + (r - ‖v‖) / 4 * 1 := by
        rw [hnorm]
        gcongr
      _ < r := by linarith
  have hh_tendsto : Tendsto h atTop (𝓝[≠] (0 : ℂ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
      (Eventually.of_forall fun n => hh_ne n)
    have ht0 : Tendsto (fun n : ℕ => (r - ‖v‖) / 4 * (1 / ((n : ℝ) + 1))) atTop (𝓝 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul ((r - ‖v‖) / 4)
    have ht0c : Tendsto h atTop (𝓝 ((0 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.continuousAt.tendsto.comp ht0
    rwa [Complex.ofReal_zero] at ht0c
  refine aestronglyMeasurable_of_tendsto_ae atTop
    (f := fun n ω => (h n)⁻¹ • (F ω (v + h n) - F ω v))
    (fun n => ((hm (v + h n) (hh_mem n)).sub (hm v hv)).const_smul (h n)⁻¹)
    (Eventually.of_forall fun ω => ?_)
  have hda : HasDerivAt (F ω) (deriv (F ω) v) v :=
    ((hd ω).differentiableAt (isOpen_ball.mem_nhds hv)).hasDerivAt
  exact hda.tendsto_slope_zero.comp hh_tendsto

private lemma differentiableOn_integral_ball {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (F : Ω → ℂ → ℂ) (r M : ℝ) (hr : 0 < r)
    (hd : ∀ ω, DifferentiableOn ℂ (F ω) (ball 0 r))
    (hb : ∀ ω, ∀ v ∈ ball (0 : ℂ) r, ‖F ω v‖ ≤ M)
    (hm : ∀ v ∈ ball (0 : ℂ) r, AEStronglyMeasurable (fun ω => F ω v) μ) :
    DifferentiableOn ℂ (fun v => ∫ ω, F ω v ∂μ) (ball 0 r) := by
  intro v hv
  have hvNorm : ‖v‖ < r := by rwa [mem_ball_zero_iff] at hv
  have hδ : 0 < r - ‖v‖ := sub_pos.mpr hvNorm
  have hsub : ball v ((r - ‖v‖) / 2) ⊆ ball (0 : ℂ) r := by
    intro z hz
    have hz' : ‖z - v‖ < (r - ‖v‖) / 2 := by rwa [mem_ball, dist_eq_norm] at hz
    rw [mem_ball_zero_iff]
    calc
      ‖z‖ = ‖(z - v) + v‖ := by ring_nf
      _ ≤ ‖z - v‖ + ‖v‖ := norm_add_le _ _
      _ < (r - ‖v‖) / 2 + ‖v‖ := by gcongr
      _ < r := by linarith
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z ω => F ω z) (F' := fun z ω => deriv (F ω) z)
    (s := ball v ((r - ‖v‖) / 2)) (bound := fun _ : Ω => M / ((r - ‖v‖) / 4))
    (isOpen_ball.mem_nhds (mem_ball_self (half_pos hδ)))
    (eventually_of_mem (isOpen_ball.mem_nhds hv) hm)
    (Integrable.of_bound (hm v hv) M (Eventually.of_forall fun ω => hb ω v hv))
    (aestronglyMeasurable_deriv_of_ball_local hd hm hv)
    (Eventually.of_forall fun ω z hz => norm_deriv_le_cauchy_local (hd ω) (hb ω) hv hz)
    (integrable_const _)
    (Eventually.of_forall fun ω z hz =>
      ((hd ω).differentiableAt (isOpen_ball.mem_nhds (hsub hz))).hasDerivAt)
  exact hres.2.differentiableAt.differentiableWithinAt

section Model

variable {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} (P : DirectedProblem V d)
  (Qd : Quadrature d m) (t H Qlen r₁ : ℕ) (κ c : ℚ) (B : ℕ) {Tag : Type} [Fintype Tag]
  [DecidableEq Tag] (K : PhiConst2) (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
  (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) [IsProbabilityMeasure (RD4V4.muH4 K P X Gn Vl)]
  (certEv : Word d t × (Fin t → Fin m) → Hid2.Hid K X.toV2 → ℕ → ℕ → Prop)
  (Ci : RD4L.ImpCoef d m (Hid2.Hid0 X.toV2)) (cap : ℕ)
  (rq : Word d t → (Fin t → Fin m) → RD4L.HdT K X (Tag := Tag) →
    RD4L.ReqDatum (Finset (RD4V4.PcT K P X Gn Vl) × Finset (RD4V4.NmT K P X Gn Vl)) t Qlen d)
  (R7 : RD4L.D7Rest m P t H Qlen r₁ κ c B (Hid2.Hid0 X.toV2) (RD4L.HdT K X (Tag := Tag))
    (RD4V4.NmT K P X Gn Vl) (wK (RD4V4.N4 K P X Gn Vl)))

/-- The frozen `hol_model4` statement, proved from `RD4V4N_phi_reg.lean:228`. -/
theorem hol_model4_proof (ext : Word d t → ℝ) (r M : ℝ) (hK : K.Ok) (hd : 2 ≤ d)
    (hℓ : ∀ a, 1 ≤ Hid2.ℓA X.toV2 a) (hV : RD4V4.ValsHol K P X Gn Vl r M) (hB : RD4L.ValsBdd P X Vl)
    (hM : RD4L.ValsMeas4 P X Vl) (hdom : R7.dom ⊆ Metric.ball 0 r) :
    ∀ w ρ α k, DifferentiableOn ℂ
      ((RD4V4.model4 P Qd t H Qlen r₁ κ c B K X Gn Vl ext certEv Ci cap rq R7).base.Φv w ρ α k)
      (RD4V4.model4 P Qd t H Qlen r₁ κ c B K X Gn Vl ext certEv Ci cap rq R7).base.dom := by
  classical
  letI : IsProbabilityMeasure (X.muPhi3 K P) := muPhi2_isProb K hK P hd X.toV2 hℓ
  have hreg := RD4V4.phi_reg_proof K P X Gn Vl r M hV hB hM
  intro w ρ α k
  let μ : Measure (Hid2.Hid K X.toV2) := X.muPhi3 K P
  let F : Hid2.Hid K X.toV2 → ℂ → ℂ := fun η v =>
    ∑ a : (RD4V4.In4 K P X Gn Vl).toIn2.A20H K,
      ((RD4V4.In4 K P X Gn Vl).toIn2.a20Law K a : ℂ) *
        AddMonoidAlgebra.coeff
          (PhiIn.setE1 ((RD4V4.In4 K P X Gn Vl).phiPoly K t (w, ρ) η a v)) (PhiIn.expUZ α k)
  have hF_hol : ∀ η, DifferentiableOn ℂ (F η) (ball 0 r) := fun η =>
    DifferentiableOn.fun_sum fun a _ => ((hreg (w, ρ) a α k).2.2 η).const_mul _
  choose Ma hMa using fun a => (hreg (w, ρ) a α k).2.1
  let M' : ℝ := ∑ a : (RD4V4.In4 K P X Gn Vl).toIn2.A20H K,
    ‖((RD4V4.In4 K P X Gn Vl).toIn2.a20Law K a : ℂ)‖ * Ma a
  have hF_bdd : ∀ η, ∀ v ∈ ball (0 : ℂ) r, ‖F η v‖ ≤ M' := fun η v hv => by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hMa a η v hv) (norm_nonneg _)
  have hF_meas : ∀ v ∈ ball (0 : ℂ) r, AEStronglyMeasurable (fun η => F η v) μ := fun v hv =>
    Finset.aestronglyMeasurable_fun_sum univ fun a _ =>
      ((hreg (w, ρ) a α k).1 v hv).const_mul _
  change DifferentiableOn ℂ (fun v => (ext w : ℂ) * ∫ η, F η v ∂μ) R7.dom
  exact ((differentiableOn_integral_ball μ F r M' hV.1 hF_hol hF_bdd hF_meas).const_mul
    (ext w : ℂ)).mono hdom

end Model

end CritFPTAS.ReadoutAsm4.N
