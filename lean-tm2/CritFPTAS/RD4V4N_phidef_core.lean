import CritFPTAS.RD4V4Lib
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Proof of node `phidef_core`, v4 (`RD4V4N_phidef_core`; port of the v3 proof `RD4LN_phidef_core`, sorry-free)

Source: `combination.md:9`; `RD4LDefs.lean:458, 608–649`.
-/

noncomputable section

namespace CritFPTAS.RD4V4

open CritFPTAS.RD4L (piC PiCountIface GraphBallCardIface toNKind ImpCoef foreFac z12Rec ReqDatum
  qbReq ReqDatumOK D7Rest HdT ValsBdd ValsMeas4 ReadCodeOK ImpAgree Ccode FieldRd4 FieldPhidef
  FieldNames FieldXsplit FieldReqexp FieldLocl45 NForeFacD NWithA20Int NTaylorInt NReqExpand NWLaw
  NReqWitness NReadCodeWitness P1v X1v)

open Finset MeasureTheory CritFPTAS.SC.Phi CritFPTAS.AH

/-- D7 (`combination.md:9`): `phidef` from D1–D6 (the analytic and measure glue). -/
theorem phidef_core_proof {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ} (P : DirectedProblem V d)
    (Qd : Quadrature d m) (t H Qlen r₁ : ℕ) (κ c : ℚ) (B : ℕ) {Tag : Type} [Fintype Tag]
    [DecidableEq Tag] (K : PhiConst2) (X : Hid3.HidIdx3 V d) (Gn : UnivGen d)
    (Vl : Vals3.Vals d m t (Hid2.Hid0 X.toV2) Tag V) [IsProbabilityMeasure (muH4 K P X Gn Vl)]
    (ext : Word d t → ℝ) (certEv : Word d t × (Fin t → Fin m) → Hid2.Hid K X.toV2 → ℕ → ℕ → Prop)
    (Ci : ImpCoef d m (Hid2.Hid0 X.toV2)) (cap : ℕ)
    (rq : Word d t → (Fin t → Fin m) → HdT K X (Tag := Tag) →
      ReqDatum (Finset (PcT K P X Gn Vl) × Finset (NmT K P X Gn Vl)) t Qlen d)
    (R7 : D7Rest m P t H Qlen r₁ κ c B (Hid2.Hid0 X.toV2) (HdT K X (Tag := Tag))
      (NmT K P X Gn Vl) (wK (N4 K P X Gn Vl)))
    (Dp : V → ℝ) (rb bexp n : ℕ) (T r : ℝ)
    (hK : K.Ok) (hd : 2 ≤ d) (hℓ : ∀ a, 1 ≤ Hid2.ℓA X.toV2 a) (hH : H ≤ K.Hc) (hr : 0 < r)
    (hext : ∀ w, ext w = maskV P n T t w * cstar d * P.dampU Dp rb bexp t w)
    (h1 : NWithA20Int) (h2 : NTaylorInt) (h3 : NTaylorPoly K P X Gn Vl)
    (h4 : NCostCut K P X Gn Vl H) (h5 : NRegroup K P X Gn Vl) (h6 : NPhiReg K P X Gn Vl r) :
    FieldPhidef (model4 P Qd t H Qlen r₁ κ c B K X Gn Vl ext certEv Ci cap rq R7) Dp rb bexp n T := by
  intro w _ ρ α k β _ hk hβ
  let μ : Measure (Hid2.Hid K X.toV2) := X.muPhi3 K P
  let wt : (Tag → Fin (2 * K.M20 + 1) × Fin (2 * K.M20 + 1)) → ℝ := (In4 K P X Gn Vl).toIn2.a20Law K
  have hμProb : IsProbabilityMeasure μ := muPhi2_isProb K hK P hd X.toV2 hℓ
  have hwt : ∀ a, 0 ≤ wt a := (a20Law_prob K hK (In4 K P X Gn Vl).toIn2).1
  let g : (Tag → Fin (2 * K.M20 + 1) × Fin (2 * K.M20 + 1)) → Hid2.Hid K X.toV2 → ℂ → ℂ :=
    fun a η v => AddMonoidAlgebra.coeff
      (PhiIn.setE1 ((In4 K P X Gn Vl).phiPoly K t (w, ρ) η a v)) (PhiIn.expUZ α k)
  let F : Hid2.Hid K X.toV2 → ℂ → ℂ := fun η v =>
    ∑ a : Tag → Fin (2 * K.M20 + 1) × Fin (2 * K.M20 + 1), (wt a : ℂ) * g a η v
  let f : HdT K X (Tag := Tag) → ℂ := open Classical in fun x =>
    coefRet α k β (∑ 𝔭 ∈ univ.filter
      ((model4 P Qd t H Qlen r₁ κ c B K X Gn Vl ext certEv Ci cap rq R7).base.PValid w ρ x),
      (model4 P Qd t H Qlen r₁ κ c B K X Gn Vl ext certEv Ci cap rq R7).base.wPl w ρ x 𝔭)
  have h6' : ∀ a : Tag → Fin (2 * K.M20 + 1) × Fin (2 * K.M20 + 1),
      (∀ v ∈ Metric.ball (0 : ℂ) r, AEStronglyMeasurable (fun η => g a η v) μ) ∧
      (∃ Ma : ℝ, ∀ η, ∀ v ∈ Metric.ball (0 : ℂ) r, ‖g a η v‖ ≤ Ma) ∧
      ∀ η, DifferentiableOn ℂ (g a η) (Metric.ball 0 r) := fun a => h6 (w, ρ) a α k
  have hfg : ∀ (η : Hid2.Hid K X.toV2) (a : Tag → Fin (2 * K.M20 + 1) × Fin (2 * K.M20 + 1)),
      f (η, a) = taylorCoef β (g a η) := by
    intro η a
    have hreg := h5 (w, ρ) η a
    have hcut := h4 (w, ρ) η a α k β hk
    have htay := h3 (w, ρ) η a α k β (hβ.trans hH)
    dsimp only [f, g]
    rw [htay, hcut, hreg]
    rfl
  have hIntA : ∀ a : Tag → Fin (2 * K.M20 + 1) × Fin (2 * K.M20 + 1),
      Integrable (fun η => f (η, a)) μ := by
    intro a
    obtain ⟨hmeas, ⟨Ma, hbdd⟩, hhol⟩ := h6' a
    have hInt := (h2 μ (g a) r Ma hr hhol hbdd hmeas β).1
    simpa only [hfg] using hInt
  have hA20 := h1 μ wt hwt f hIntA
  refine ⟨hA20.1, ?_⟩
  have hF_hol : ∀ η, DifferentiableOn ℂ (F η) (Metric.ball 0 r) := fun η =>
    DifferentiableOn.fun_sum fun a _ => ((h6' a).2.2 η).const_mul (wt a : ℂ)
  choose Ma hMa using fun a => (h6' a).2.1
  let M : ℝ := ∑ a : Tag → Fin (2 * K.M20 + 1) × Fin (2 * K.M20 + 1), ‖(wt a : ℂ)‖ * Ma a
  have hF_bdd : ∀ η, ∀ v ∈ Metric.ball (0 : ℂ) r, ‖F η v‖ ≤ M := fun η v hv => by
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (hMa a η v hv) (norm_nonneg _)
  have hF_meas : ∀ v ∈ Metric.ball (0 : ℂ) r, AEStronglyMeasurable (fun η => F η v) μ := fun v hv =>
    Finset.aestronglyMeasurable_fun_sum univ fun a _ =>
      ((h6' a).1 v hv).const_mul (wt a : ℂ)
  have hF_tay := (h2 μ F r M hr hF_hol hF_bdd hF_meas β).2
  have hF_pt : ∀ η, taylorCoef β (F η) =
      ∑ a : Tag → Fin (2 * K.M20 + 1) × Fin (2 * K.M20 + 1), (wt a : ℂ) * f (η, a) := by
    intro η
    have hcd : ∀ a : Tag → Fin (2 * K.M20 + 1) × Fin (2 * K.M20 + 1),
        ContDiffAt ℂ (β : ℕ) (fun v => (wt a : ℂ) * g a η v) 0 := by
      intro a
      have hcdOn : ContDiffOn ℂ (β : ℕ) (g a η) (Metric.ball 0 r) :=
        ((h6' a).2.2 η).contDiffOn Metric.isOpen_ball
      have hcdAt : ContDiffAt ℂ (β : ℕ) (g a η) 0 :=
        hcdOn.contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr))
      exact contDiffAt_const.mul hcdAt
    unfold taylorCoef
    rw [iteratedDeriv_fun_sum (fun a _ => hcd a), Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [iteratedDeriv_const_mul_field, hfg η a]
    unfold taylorCoef
    ring
  have hIntSum : ∫ η, taylorCoef β (F η) ∂μ =
      ∑ a : Tag → Fin (2 * K.M20 + 1) × Fin (2 * K.M20 + 1), (wt a : ℂ) * ∫ η, f (η, a) ∂μ := by
    simp_rw [hF_pt]
    rw [integral_finsetSum _ fun a _ => (hIntA a).const_mul (wt a : ℂ)]
    refine Finset.sum_congr rfl fun a _ => integral_const_mul _ _
  calc taylorCoef β ((model4 P Qd t H Qlen r₁ κ c B K X Gn Vl ext certEv Ci cap rq R7).base.Φv w ρ α k)
      = taylorCoef β (fun v => (ext w : ℂ) * ∫ η, F η v ∂μ) := rfl
    _ = (ext w : ℂ) * taylorCoef β (fun v => ∫ η, F η v ∂μ) := by
          unfold taylorCoef; rw [iteratedDeriv_const_mul_field]; ring
    _ = (ext w : ℂ) * ∫ η, taylorCoef β (F η) ∂μ := by rw [hF_tay]
    _ = (ext w : ℂ) * ∑ a, (wt a : ℂ) * ∫ η, f (η, a) ∂μ := by rw [hIntSum]
    _ = (ext w : ℂ) * ∫ x, f x ∂Hid2.withA20 μ wt := by rw [← hA20.2]
    _ = ((maskV P n T t w * cstar d * P.dampU Dp rb bexp t w : ℝ) : ℂ) *
          ∫ x, f x ∂Hid2.withA20 μ wt := by rw [hext w]

end CritFPTAS.RD4V4
