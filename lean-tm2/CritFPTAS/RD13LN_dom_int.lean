import CritFPTAS.RD13LDefs

/-!
# RD13 node proof: `dom_int` (monotonicity of the integrated (R19), (B26) shapes; statement review 2026-12-25)
-/

noncomputable section

namespace CritFPTAS.RD13L.N

open Finset Real MeasureTheory CritFPTAS.RD13L

/-- `bareE` is monotone in its integrand on bare-simple words (`AHRDModel.lean:135`). -/
private theorem bareE_mono' {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ}
    (P : DirectedProblem V d) (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ) (t : ℕ)
    (F G : Word d t → (Fin t → Fin m) → ℝ) (h : ∀ w, (P.bareRun w).isSome → ∀ ρ, F w ρ ≤ G w ρ) :
    AH.bareE P Qd n T t F ≤ AH.bareE P Qd n T t G := by
  unfold AH.bareE
  refine sum_le_sum fun w _ => ?_
  split_ifs with hw
  · refine mul_le_mul_of_nonneg_left (sum_le_sum fun ρ _ =>
      mul_le_mul_of_nonneg_left (h w hw ρ) (AH.postW_nonneg Qd w ρ)) ?_
    exact mul_nonneg (by unfold CritFPTAS.mass; positivity) (Probe2A5.maskBare_nonneg P n T w)
  · exact le_rfl

/-- The (R19) integrand is measurable in the hidden data when the envelopes are (`AHRDv2Model.lean:62`). -/
private theorem meas_bareE_win {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ}
    (P : DirectedProblem V d) (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ) (t : ℕ) {Ω : Type}
    [MeasurableSpace Ω] (W : Word d t → Ω → ℕ → ℕ → ℝ) (c b₀ : ℝ)
    (hm : ∀ w s' m', Measurable (fun η => W w η s' m')) :
    Measurable (fun η => AH.bareE P Qd n T t
      (fun w _ => Real.exp (c * AH.winSumW t b₀ (W w η)))) := by
  unfold AH.bareE AH.winSumW
  refine Finset.measurable_sum _ fun w _ => ?_
  split_ifs
  · refine measurable_const.mul (Finset.measurable_sum _ fun ρ _ => measurable_const.mul ?_)
    refine Measurable.exp (measurable_const.mul ?_)
    refine Finset.measurable_sum (f := fun s' η => ∑ m' ∈ Icc 1 (t+1),
      Real.exp (-(b₀ * m')) * W w η s' m' ^ 2) (range (t+1)) fun s' _ => ?_
    refine Finset.measurable_sum (f := fun (m' : ℕ) η => Real.exp (-(b₀ * m')) * W w η s' m' ^ 2)
      (Icc 1 (t+1)) fun m' _ => ?_
    exact measurable_const.mul ((hm w s' m').pow_const 2)
  · exact measurable_const

/-- The (B26) integrand is measurable in the hidden data when the slot values are (`AHRDv2Model.lean:73`). -/
private theorem meas_bareE_bsl {V : Type} [Fintype V] [DecidableEq V] {d m : ℕ}
    (P : DirectedProblem V d) (Qd : AH.Quadrature d m) (n : ℕ) (T : ℝ) (t : ℕ) {Ω : Type}
    [MeasurableSpace Ω] (Bs : Word d t → Ω → ℕ → Fin d → ℂ) (c : ℝ)
    (hm : ∀ w j x, Measurable (fun η => Bs w η j x)) :
    Measurable (fun η => AH.bareE P Qd n T t
      (fun w _ => Real.exp (c * AH.bslSumW t (Bs w η)))) := by
  unfold AH.bareE AH.bslSumW
  refine Finset.measurable_sum _ fun w _ => ?_
  split_ifs
  · refine measurable_const.mul (Finset.measurable_sum _ fun ρ _ => measurable_const.mul ?_)
    refine Measurable.exp (measurable_const.mul ?_)
    refine Finset.measurable_sum (f := fun j η => ∑ x : Fin d, ‖Bs w η j x‖ ^ 2)
      (range (t+1)) fun j _ => ?_
    refine Finset.measurable_sum (f := fun x η => ‖Bs w η j x‖ ^ 2) univ fun x _ => ?_
    exact ((hm w j x).norm).pow_const 2
  · exact measurable_const

/-- The integrated (R19) and (B26) bounds pass to measurable dominated forecasts (`combination.md:23-26`; `stops.md:3`). -/
theorem dom_int_proof (d : ℕ) : DomIntStmt d := by
  intro V _ _ m P Qd n T t Ω _ μΦ
  constructor
  · intro W W' c19 C19 hc hdom hm hR b₀ hb₀
    obtain ⟨hI, hle⟩ := hR b₀ hb₀
    have hpt : ∀ η, AH.bareE P Qd n T t
        (fun w _ => Real.exp (c19 b₀ * AH.winSumW t b₀ (W' w η))) ≤
        AH.bareE P Qd n T t (fun w _ => Real.exp (c19 b₀ * AH.winSumW t b₀ (W w η))) := fun η =>
      bareE_mono' P Qd n T t _ _ fun w hw _ => Real.exp_le_exp.2 <|
        mul_le_mul_of_nonneg_left (hdom w hw η b₀ hb₀) (hc b₀ hb₀)
    have h0 : ∀ η, 0 ≤ AH.bareE P Qd n T t
        (fun w _ => Real.exp (c19 b₀ * AH.winSumW t b₀ (W' w η))) :=
      fun η => AH.bareE_nonneg' P Qd n T t _ fun _ _ => (Real.exp_pos _).le
    have hI' : Integrable (fun η => AH.bareE P Qd n T t
        (fun w _ => Real.exp (c19 b₀ * AH.winSumW t b₀ (W' w η)))) μΦ :=
      hI.mono (meas_bareE_win P Qd n T t W' (c19 b₀) b₀ hm).aestronglyMeasurable
        (Filter.Eventually.of_forall fun η => by
          rw [Real.norm_of_nonneg (h0 η), Real.norm_of_nonneg ((h0 η).trans (hpt η))]
          exact hpt η)
    exact ⟨hI', (integral_mono hI' hI hpt).trans hle⟩
  · intro Bs Bs' c26 C26 hc hdom hm hR
    obtain ⟨hI, hle⟩ := hR
    have hpt : ∀ η, AH.bareE P Qd n T t
        (fun w _ => Real.exp (c26 * AH.bslSumW t (Bs' w η))) ≤
        AH.bareE P Qd n T t (fun w _ => Real.exp (c26 * AH.bslSumW t (Bs w η))) := fun η =>
      bareE_mono' P Qd n T t _ _ fun w hw _ => Real.exp_le_exp.2 <|
        mul_le_mul_of_nonneg_left (hdom w hw η) hc
    have h0 : ∀ η, 0 ≤ AH.bareE P Qd n T t
        (fun w _ => Real.exp (c26 * AH.bslSumW t (Bs' w η))) :=
      fun η => AH.bareE_nonneg' P Qd n T t _ fun _ _ => (Real.exp_pos _).le
    have hI' : Integrable (fun η => AH.bareE P Qd n T t
        (fun w _ => Real.exp (c26 * AH.bslSumW t (Bs' w η)))) μΦ :=
      hI.mono (meas_bareE_bsl P Qd n T t Bs' c26 hm).aestronglyMeasurable
        (Filter.Eventually.of_forall fun η => by
          rw [Real.norm_of_nonneg (h0 η), Real.norm_of_nonneg ((h0 η).trans (hpt η))]
          exact hpt η)
    exact ⟨hI', (integral_mono hI' hI hpt).trans hle⟩

end CritFPTAS.RD13L.N
