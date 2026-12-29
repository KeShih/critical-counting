import CritFPTAS.SCSparseEmitDefs

/-!
# SPARSE-EMIT node [S15-PROBE-LOCAL] `s15_probe_local` (PROVED)

Proves `S15ProbeLocalStmt` (`SCSparseEmitDefs.lean`, `proof/sparse.md:235–240`, `proof/chain.md:167`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCSparseEmit
namespace N

open Finset SCSparse

/-- Pointwise `(S15)` linear bound from `S5Shape` and two real probes (`proof/sparse.md:235–240`, `proof/chain.md:167`). -/
theorem s15_probe_local_proof : S15ProbeLocalStmt := by
  intro V _ Y' F u N τ C5 A0 aT hτ hC5 hA0 haT haTτ hu hGradIm hS5 r hr
  have hone : ∀ (σ : ℝ), |σ| = 1 →
      (σ * aT) * (∑ i ∈ Y', (gradLog F i (cl u)).re * r i) ≤
        max 0 (Real.log ‖F (fun i => (u i : ℂ) + ((σ * aT : ℝ) : ℂ) * (r i : ℂ))‖) +
        (aT ^ 2 / 2) * |∑ i ∈ Y', ∑ j ∈ Y', r i * N i j * r j| + C5 * A0 * aT ^ 2 := by
    intro σ hσ
    let y : V → ℂ := fun i => (u i : ℂ) + ((σ * aT : ℝ) : ℂ) * (r i : ℂ)
    have hdiff : ∀ i ∈ Y', ‖y i - cl u i‖ ≤ aT := fun i hi => by
      have e : y i - cl u i = (((σ * aT) * r i : ℝ) : ℂ) := by
        dsimp only [y, cl]; push_cast; ring
      rw [e, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul, hσ, one_mul,
        abs_of_pos haT]
      calc aT * |r i| ≤ aT * 1 := mul_le_mul_of_nonneg_left (hr i hi) haT.le
        _ = aT := mul_one _
    have hyDom : InDom τ Y' y := fun i hi =>
      ⟨u i, (hu i hi).1, (hu i hi).2, (hdiff i hi).trans haTτ⟩
    obtain ⟨hexp, hrem⟩ := hS5 y hyDom
    have hremBd := (hrem aT haT.le hdiff).1
    have hlog : (logSeg F Y' (cl u) y).re = Real.log ‖F y‖ := by
      rw [← hexp, Complex.norm_exp, Real.log_exp]
    have hrem_re : (remQ F Y' (cl u) N y).re =
        (logSeg F Y' (cl u) y).re -
          (σ * aT) * (∑ i ∈ Y', (gradLog F i (cl u)).re * r i) -
          (aT ^ 2 / 2) * (∑ i ∈ Y', ∑ j ∈ Y', r i * N i j * r j) := by
      unfold remQ
      have hlin_re : (∑ i ∈ Y', gradLog F i (cl u) * (y i - cl u i)).re =
          (σ * aT) * ∑ i ∈ Y', (gradLog F i (cl u)).re * r i := by
        rw [Complex.re_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have e : y i - cl u i = (((σ * aT) * r i : ℝ) : ℂ) := by
          dsimp only [y, cl]; push_cast; ring
        rw [e, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
        ring
      have hquad_re : ((1 / 2 : ℂ) * ∑ i ∈ Y', ∑ j ∈ Y',
            (N i j : ℂ) * (y i - cl u i) * (y j - cl u j)).re =
          (aT ^ 2 / 2) * ∑ i ∈ Y', ∑ j ∈ Y', r i * N i j * r j := by
        have hσ2 : σ ^ 2 = 1 := by
          have := sq_abs σ; rw [hσ, one_pow] at this; exact this.symm
        have hcast : (1 / 2 : ℂ) * ∑ i ∈ Y', ∑ j ∈ Y',
            (N i j : ℂ) * (y i - cl u i) * (y j - cl u j) =
            (((aT ^ 2 / 2) * ∑ i ∈ Y', ∑ j ∈ Y', r i * N i j * r j : ℝ) : ℂ) := by
          push_cast
          rw [Finset.mul_sum]
          have h1 : (aT : ℂ) ^ 2 / 2 * ∑ i ∈ Y', ∑ j ∈ Y', (r i : ℂ) * (N i j : ℂ) * (r j : ℂ) =
              ∑ i ∈ Y', ∑ j ∈ Y', ((aT : ℂ) ^ 2 / 2) * ((r i : ℂ) * (N i j : ℂ) * (r j : ℂ)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.mul_sum]
          rw [Finset.mul_sum] at *
          refine Finset.sum_congr rfl fun i hi => ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          have ei : y i - cl u i = (σ : ℂ) * (aT : ℂ) * (r i : ℂ) := by
            dsimp only [y, cl]; push_cast; ring
          have ej : y j - cl u j = (σ : ℂ) * (aT : ℂ) * (r j : ℂ) := by
            dsimp only [y, cl]; push_cast; ring
          have hσ2c : (σ : ℂ) ^ 2 = 1 := by exact_mod_cast hσ2
          rw [ei, ej]
          calc (1 / 2 : ℂ) * ((N i j : ℂ) * ((σ : ℂ) * (aT : ℂ) * (r i : ℂ)) *
                ((σ : ℂ) * (aT : ℂ) * (r j : ℂ)))
              = (σ : ℂ) ^ 2 * ((aT : ℂ) ^ 2 / 2 * ((r i : ℂ) * (N i j : ℂ) * (r j : ℂ))) := by ring
            _ = (aT : ℂ) ^ 2 / 2 * ((r i : ℂ) * (N i j : ℂ) * (r j : ℂ)) := by rw [hσ2c, one_mul]
        rw [hcast, Complex.ofReal_re]
      simp only [Complex.sub_re, Complex.add_re, hlin_re, hquad_re]
      ring
    have hrem_abs : -(C5 * A0 * aT ^ 2) ≤ (remQ F Y' (cl u) N y).re := by
      have h1 : |(remQ F Y' (cl u) N y).re| ≤ ‖remQ F Y' (cl u) N y‖ :=
        Complex.abs_re_le_norm _
      linarith [(abs_le.1 (h1.trans hremBd)).1]
    have hq_le : -(∑ i ∈ Y', ∑ j ∈ Y', r i * N i j * r j) ≤
        |∑ i ∈ Y', ∑ j ∈ Y', r i * N i j * r j| := neg_le_abs _
    have hlog_le : Real.log ‖F y‖ ≤ max 0 (Real.log ‖F y‖) := le_max_right _ _
    have ha2 : 0 ≤ aT ^ 2 / 2 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hq_le ha2]
  have hpos := hone 1 (by norm_num)
  have hneg := hone (-1) (by norm_num)
  simp only [one_mul, neg_mul] at hpos hneg
  have hmax1 : 0 ≤ max 0 (Real.log ‖F (fun i => (u i : ℂ) + (aT : ℂ) * (r i : ℂ))‖) :=
    le_max_left _ _
  have hmax2 : 0 ≤ max 0 (Real.log ‖F (fun i => (u i : ℂ) + ((-aT : ℝ) : ℂ) * (r i : ℂ))‖) :=
    le_max_left _ _
  have hsum_im : (∑ i ∈ Y', gradLog F i (cl u) * (r i : ℂ)).im = 0 := by
    rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, hGradIm i hi]
    ring
  have hsum_re : (∑ i ∈ Y', gradLog F i (cl u) * (r i : ℂ)).re =
      ∑ i ∈ Y', (gradLog F i (cl u)).re * r i := by
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hnorm : ‖∑ i ∈ Y', gradLog F i (cl u) * (r i : ℂ)‖ =
      |∑ i ∈ Y', (gradLog F i (cl u)).re * r i| := by
    have heq : ∑ i ∈ Y', gradLog F i (cl u) * (r i : ℂ) =
        ((∑ i ∈ Y', (gradLog F i (cl u)).re * r i : ℝ) : ℂ) :=
      Complex.ext (by simp [hsum_re]) (by simp [hsum_im])
    rw [heq, Complex.norm_real, Real.norm_eq_abs]
  rw [hnorm]
  have habs : aT * |∑ i ∈ Y', (gradLog F i (cl u)).re * r i| ≤
      (max 0 (Real.log ‖F (fun i => (u i : ℂ) + (aT : ℂ) * (r i : ℂ))‖) +
        max 0 (Real.log ‖F (fun i => (u i : ℂ) + ((-aT : ℝ) : ℂ) * (r i : ℂ))‖)) +
      (aT ^ 2 / 2) * |∑ i ∈ Y', ∑ j ∈ Y', r i * N i j * r j| + C5 * A0 * aT ^ 2 := by
    rw [show aT * |∑ i ∈ Y', (gradLog F i (cl u)).re * r i| =
        |aT * ∑ i ∈ Y', (gradLog F i (cl u)).re * r i| by rw [abs_mul, abs_of_pos haT], abs_le]
    constructor <;> linarith
  have hdiv : |∑ i ∈ Y', (gradLog F i (cl u)).re * r i| ≤
      ((max 0 (Real.log ‖F (fun i => (u i : ℂ) + (aT : ℂ) * (r i : ℂ))‖) +
          max 0 (Real.log ‖F (fun i => (u i : ℂ) + ((-aT : ℝ) : ℂ) * (r i : ℂ))‖)) +
        (aT ^ 2 / 2) * |∑ i ∈ Y', ∑ j ∈ Y', r i * N i j * r j| + C5 * A0 * aT ^ 2) / aT := by
    rw [le_div_iff₀ haT]; linarith
  refine hdiv.trans (le_of_eq ?_)
  field_simp [haT.ne']

end N
end SCSparseEmit
end CritFPTAS
