import CritFPTAS.SCClkRowsDefsStmt

/-!
# scclkrows node `row_cont` (ROW-CONT; v1, review P2): proof (sorry-free)

Frozen statement: `SCClkRowsNodes.lean` v1, line 222 (`N.row_cont`), signature copied verbatim
from `frozen/scclkrows/plan/PlanSigs.lean` (node-file convention, design report §11.2). No
`may_assume` hypotheses.

Source (observing.tex §`clockrest`): "uniform over the model and extending to zero activities by
continuity of (normcov)"; exterior.tex (covpoint): "Both estimates extend to the closed activity
range by continuity".

Proof. Put `b_s = (1 − s) b + s λ_c`. For `s ∈ (0,1)` the vector `b_s` lies in `[0, λ_c]` and is
`≥ s λ_c > 0` everywhere (`lamc_pos hd`), so the hypothesis gives `F(s) ≤ R`, where
`F(s) = Σ_{x∈U} N_{b_s}(v,x)²`. Each `Z_S(b_s) = Σ_J Π_{u∈J} b_s(u)` is a polynomial in `s`
(`continuous_finsetSum`, `continuous_finsetProd`), the `if`s in `ncov` do not depend on the
activities, and `Z_T(b_0) = Z_T(b) > 0` (`SCClock.Zw_pos`, `b ≥ 0`), so `F` is continuous at `0`
(`ContinuousAt.div`). Since `b_0 = b`, `F(s) → F(0) = Σ_{x∈U} N_b(v,x)²` along `𝓝[>] 0`, and
`le_of_tendsto` concludes.

Reused: `SCClock.Zw`, `SCClock.Zw_pos` (SCClockHC, root), `lamc_pos` (Basic, root), `ncov`
(SCClkRowsDefs); Mathlib `continuous_finsetSum`, `continuous_finsetProd`, `ContinuousAt.div`,
`ContinuousAt.pow`, `ContinuousAt.mul`, `ContinuousAt.sub`, `continuousAt_const`,
`tendsto_finsetSum`, `ContinuousAt.tendsto`, `Filter.Tendsto.mono_left`, `nhdsWithin_le_nhds`,
`Ioo_mem_nhdsGT`, `le_of_tendsto`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkRows
namespace NP

open Finset SimpleGraph Filter Topology

/-- `Z_S` along a continuous path of activity vectors is continuous (a finite sum of finite
products). -/
theorem row_cont_Zw_continuous {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : ℝ → V → ℝ) (hf : ∀ u, Continuous fun s => f s u) (S : Finset V) :
    Continuous fun s => SCClock.Zw G (f s) S := by
  unfold SCClock.Zw
  exact continuous_finsetSum _ fun J _ => continuous_finsetProd _ fun u _ => hf u

/-- `N(x,y)` along a continuous path of activity vectors is continuous at every parameter where
`Z_T ≠ 0`. -/
theorem row_cont_ncov_continuousAt {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : ℝ → V → ℝ) (hf : ∀ u, Continuous fun s => f s u) (T : Finset V)
    (x y : V) (s₀ : ℝ) (hZ : SCClock.Zw G (f s₀) T ≠ 0) :
    ContinuousAt (fun s => ncov G (f s) T x y) s₀ := by
  have hZw := fun S => (row_cont_Zw_continuous G f hf S).continuousAt (x := s₀)
  by_cases h : x ∈ T ∧ y ∈ T ∧ x ≠ y
  · simp only [ncov, if_pos h]
    by_cases ha : G.Adj x y
    · simp only [if_pos ha]
      exact ((continuousAt_const.mul (hZw T)).sub ((hZw _).mul (hZw _))).div ((hZw T).pow 2)
        (pow_ne_zero 2 hZ)
    · simp only [if_neg ha]
      exact (((hZw _).mul (hZw T)).sub ((hZw _).mul (hZw _))).div ((hZw T).pow 2)
        (pow_ne_zero 2 hZ)
  · simp only [ncov, if_neg h]
    exact continuousAt_const

/-- **[ROW-CONT]** (frozen `N.row_cont`, `SCClkRowsNodes.lean` v1 l. 222; signature verbatim). -/
theorem row_cont_proof {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hd : 2 ≤ d) (T U : Finset V) (v : V) (R : ℝ) {b : V → ℝ}
    (hb : ∀ x, 0 ≤ b x ∧ b x ≤ lamc d)
    (h : ∀ b' : V → ℝ, (∀ x, 0 ≤ b' x ∧ b' x ≤ lamc d) → (∀ x ∈ T, 0 < b' x) →
      ∑ x ∈ U, ncov G b' T v x ^ 2 ≤ R) :
    ∑ x ∈ U, ncov G b T v x ^ 2 ≤ R := by
  have hL : 0 < lamc d := lamc_pos hd
  set f : ℝ → V → ℝ := fun s u => (1 - s) * b u + s * lamc d with hfdef
  have hf : ∀ u, Continuous fun s => f s u := fun u => by
    simp only [hfdef]
    exact ((continuous_const.sub continuous_id).mul continuous_const).add
      (continuous_id.mul continuous_const)
  have hf0 : f 0 = b := by
    funext u
    simp [hfdef]
  have hZ : SCClock.Zw G (f 0) T ≠ 0 := by
    rw [hf0]
    exact (SCClock.Zw_pos (G := G) (fun u => (hb u).1) T).ne'
  have hcont : ContinuousAt (fun s => ∑ x ∈ U, ncov G (f s) T v x ^ 2) 0 := by
    have := tendsto_finsetSum U fun x _ =>
      ((row_cont_ncov_continuousAt G f hf T v x 0 hZ).pow 2).tendsto
    exact this
  have hlim : Tendsto (fun s => ∑ x ∈ U, ncov G (f s) T v x ^ 2) (𝓝[>] (0 : ℝ))
      (𝓝 (∑ x ∈ U, ncov G b T v x ^ 2)) := by
    have h1 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa only [hf0] using h1
  refine le_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with s hs
  obtain ⟨hs0, hs1⟩ := hs
  apply h
  · intro u
    obtain ⟨hb0, hb1⟩ := hb u
    simp only [hfdef]
    constructor
    · have : 0 ≤ (1 - s) * b u := mul_nonneg (by linarith) hb0
      have : 0 ≤ s * lamc d := mul_nonneg hs0.le hL.le
      linarith
    · have : (1 - s) * b u ≤ (1 - s) * lamc d := mul_le_mul_of_nonneg_left hb1 (by linarith)
      linarith
  · intro u _
    simp only [hfdef]
    have : 0 ≤ (1 - s) * b u := mul_nonneg (by linarith) (hb u).1
    have : 0 < s * lamc d := mul_pos hs0 hL
    linarith

/-- **[ROW-CONT]** under the plan name (node-file convention §11.2, `NP.row_cont`); signature
verbatim from the frozen template. -/
theorem row_cont {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hd : 2 ≤ d) (T U : Finset V) (v : V) (R : ℝ) {b : V → ℝ}
    (hb : ∀ x, 0 ≤ b x ∧ b x ≤ lamc d)
    (h : ∀ b' : V → ℝ, (∀ x, 0 ≤ b' x ∧ b' x ≤ lamc d) → (∀ x ∈ T, 0 < b' x) →
      ∑ x ∈ U, ncov G b' T v x ^ 2 ≤ R) :
    ∑ x ∈ U, ncov G b T v x ^ 2 ≤ R :=
  row_cont_proof G hd T U v R hb h

/-- Bridge check: the node discharges the `may_assume` proposition `RowContStmt d`
(`SCClkRowsDefsStmt.lean` l. 378) used by `covpoint`, for `2 ≤ d` (the frozen node carries
`hd : 2 ≤ d`; `RowContStmt 1` is false: `lamc 1 = 0` makes its hypothesis vacuous for nonempty
`T`). -/
theorem row_cont_asStmt {d : ℕ} (hd : 2 ≤ d) : RowContStmt d := by
  intro V _ _ G _ T U v R b hb h
  exact row_cont_proof G hd T U v R hb h

end NP
end SCClkRows
end CritFPTAS

#print axioms CritFPTAS.SCClkRows.NP.row_cont_proof
#print axioms CritFPTAS.SCClkRows.NP.row_cont
#print axioms CritFPTAS.SCClkRows.NP.row_cont_asStmt
