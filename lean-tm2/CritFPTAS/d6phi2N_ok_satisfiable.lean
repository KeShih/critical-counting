import CritFPTAS.d6phi2Defs
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Node proof `ok_satisfiable` (d6phi2; frozen statement in `d6phi2Nodes`, new in the statement review)

Proves the frozen node verbatim in namespace `CritFPTAS.SC.Phi.N2` (the assembly restates it).
Imports only the sorry-free `d6phi2Defs` and Mathlib.  Reuse: the witness `K0` / `K0_ok` of the
consumer check (`scratch/d6phi2/Comp2Final.lean`), re-witnessed as the review asked (`D_c = 13`,
`B_buf = 25`, `g = 105`) for the new PARAMS-SC #47 clause `B_last + 1 ≤ D_c`; Mathlib
`ContDiffBump.normed` (`contDiff_normed`, `nonneg_normed`, `support_normed_eq`, `integral_normed`),
`Real.smoothTransition` (`contDiff`, `nonneg`, `le_one`, `zero_of_nonpos`, `one_of_one_le`),
`setIntegral_eq_integral_of_forall_compl_eq_zero`; root `SCAn.A20.a20Dens_nonneg`.
-/

namespace CritFPTAS.SC.Phi.N2

open MeasureTheory

/-- The threshold bump (center `3/4`, radii `1/8 < 1/4`), normalized. -/
noncomputable def thBump : ContDiffBump (3 / 4 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

/-- A smooth step with plateaux `[·, 1/8]` (value `0`) and `[1/2, ·]` (value `1`). -/
noncomputable def hStep (x : ℝ) : ℝ := Real.smoothTransition (4 * x - 1)

/-- The (A20) truncation degree at `ε0 = 1` (A20-POS). -/
noncomputable def M0 : ℕ := Classical.choose (SCAn.A20.a20Dens_nonneg (ε := 1) one_pos)

/-- **The constants**: `L = b = 1`, `B_last = 12 = 4(L+b+1)`, `D_c = 13 = B_last + 1`,
`B_buf = 25 = B_last + D_c`, `g = 105 > 4B_buf + 4`, `δ = 1/10`, `ω = 1/5`. -/
noncomputable def K0 : PhiConst2 where
  g := 105
  Bbuf := 25
  Blast := 12
  Dc := 13
  c1WL := 1
  Hc := 10
  ε0 := 1
  M20 := M0
  Lblk := 1
  bblk := 1
  deltaZ1 := 1 / 10
  omegaK4 := 1 / 5
  epsZ12 := 1
  CZ12 := 1
  KmarkB21 := 1
  Caux := 1
  hProm := hStep
  thDens := thBump.normed volume

theorem K0_ok : K0.Ok := by
  refine ⟨⟨by norm_num [K0, PhiConst2.toV1], by norm_num [K0, PhiConst2.toV1],
      by norm_num [K0, PhiConst2.toV1], by norm_num [K0, PhiConst2.toV1],
      by norm_num [K0, PhiConst2.toV1]⟩, by norm_num [K0], by norm_num [K0, Probe2Layout.Blast],
    ⟨by norm_num [K0], by norm_num [K0], by norm_num [K0]⟩, by norm_num [K0], by norm_num [K0],
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by norm_num [K0]⟩
  · intro n
    exact (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const))
  · intro x
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · intro n
    exact thBump.contDiff_normed
  · intro x
    exact thBump.nonneg_normed x
  · intro x hx
    have hs : x ∈ Function.support (thBump.normed volume) := hx
    rw [thBump.support_normed_eq, Real.ball_eq_Ioo] at hs
    simp only [thBump, Set.mem_Ioo] at hs
    constructor <;> linarith [hs.1, hs.2]
  · show ∫ x in Set.Icc (1 / 2 : ℝ) 1, thBump.normed volume x = 1
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero]
    · exact thBump.integral_normed
    · intro x hx
      by_contra hne
      have hs : x ∈ Function.support (thBump.normed volume) := hne
      rw [thBump.support_normed_eq, Real.ball_eq_Ioo] at hs
      simp only [thBump, Set.mem_Ioo] at hs
      exact hx ⟨by linarith [hs.1], by linarith [hs.2]⟩
  · refine ⟨1 / 8, 1 / 2, by norm_num, by norm_num, by norm_num, fun x hx => ?_, fun x hx => ?_⟩
    · exact Real.smoothTransition.zero_of_nonpos (by linarith)
    · exact Real.smoothTransition.one_of_one_le (by linarith)
  · exact Classical.choose_spec (SCAn.A20.a20Dens_nonneg (ε := 1) one_pos) M0 le_rfl

/-- **Node OK-SAT** (proved; frozen statement in `d6phi2Nodes`). -/
theorem ok_satisfiable : ∃ K : PhiConst2, K.Ok := ⟨K0, K0_ok⟩

end CritFPTAS.SC.Phi.N2
