import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D6
import CritFPTAS.CA1V2_D9

/-!
# CA-1 v2, P13. Pointwise bounds for the terminal forecasts

The three bounds in `Outputs` (J:161–163) hold on every word and hidden
draw. Use the physical rows directly, since comparison to the booked rows
in D6 requires a successful bare run. See readout.md §§2.1–2.2.
-/

namespace CritFPTAS.CA1V2J
open AH CA2 ReadoutAsm

variable {d m : ℕ}

private theorem forecast_difference (hd : 2 ≤ d) {y : ℝ} (hy : 0 ≤ y ∧ y ≤ 1) :
    |SCStops.pD d - y| ≤ 1 := by
  have h0 : 0 ≤ SCStops.pD d := by unfold SCStops.pD; positivity
  have h1 : SCStops.pD d ≤ 1 := by
    unfold SCStops.pD
    exact div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ d)) (by positivity)
  exact abs_sub_le_iff.mpr ⟨(sub_le_self _ hy.1).trans h1, (sub_le_self _ h0).trans hy.2⟩

/-- A short ordinary row contributes only its explicit term. Missing
requests also have zero baseline. The other rows use a pin or a cut. -/
private theorem baseline_bound (hd : 2 ≤ d) (L : Plan d) (x : Instc d)
    (w : Word d x.t) (η : D6.Draw x) (i : D6.Index d x.t) :
    |D6.baseline x w L η i| ≤ 1 := by
  unfold D6.baseline
  dsimp only
  split
  · exact abs_zero.le.trans zero_le_one
  unfold D6.atDepth
  dsimp only
  split
  · exact abs_zero.le.trans zero_le_one
  · split
    · exact D6.direct_bound x w hd η.spin _
    · apply forecast_difference hd
      exact SCLevels.fcCut_mem x.P.GS hd _ _ _

/-- The two readout prices are the same reserve. -/
private theorem one_le_reserve (hd : 2 ≤ d) {ε : ℝ} (h : 0 < ε) :
    1 ≤ D0.reserve hd ε h := by
  unfold D0.reserve
  apply one_le_mul_of_one_le_of_one_le
  · have := D0.small_pos hd h
    simp only [add_assoc]
    exact le_add_of_nonneg_right (by positivity)
  · exact one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) d])

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d)

local notation "L₀" => (plan hd Q ε h)

/-- Each leaf is priced at its own offset in the same scheduled window.
For an ordinary pair this gives the square of the envelope. -/
theorem fore_proof : OK (plan hd Q ε h).K ε p x →
    ∀ w η n a, some (iv L₀ p x n) = some a →
      (kind L₀ p x n = NKind.P → ‖fore L₀ p x w η n‖ ≤ env L₀ p x w η a.start a.len) ∧
      (kind L₀ p x n = NKind.O → ‖fore L₀ p x w η n‖ ≤ env L₀ p x w η a.start a.len ^ 2) := by
  intro _ w η n a ha
  cases Option.some.inj ha
  have hn : 0 ≤ env L₀ p x w η (iv L₀ p x n).start (iv L₀ p x n).len :=
    NNReal.coe_nonneg _
  have hb := D9.side_bound L₀ p x w η n
  constructor
  · intro hk
    simp only [fore, hk]
    split <;> try contradiction
    · exact hb .p _
    · exact norm_zero.le.trans hn
  · intro hk
    simp only [fore, hk]
    split <;> try contradiction
    · rw [norm_mul, sq]
      exact mul_le_mul (hb .oA _) (hb .oB _) (norm_nonneg _) hn
    · exact norm_zero.le.trans (sq_nonneg _)

/-- The finite supremum also covers windows with no requested sides. -/
theorem envBd_proof : OK (plan hd Q ε h).K ε p x →
    ∀ w η s' m', 0 ≤ env L₀ p x w η s' m' ∧ env L₀ p x w η s' m' ≤ (plan hd Q ε h).K.Wmax := by
  intro _ w η s' m'
  refine ⟨NNReal.coe_nonneg _, le_trans ?_ (one_le_reserve hd h)⟩
  rw [← NNReal.coe_one]
  apply NNReal.coe_le_coe.mpr
  exact Finset.sup_le fun i _ => Real.toNNReal_le_one.mpr
    (baseline_bound hd L₀ x w (D6.observed x L₀ p η.1) i)

/-- Arrival at the terminal still has a row. Later positions return zero. -/
theorem bslBd_proof : OK (plan hd Q ε h).K ε p x →
    ∀ w η j k, ‖bs L₀ p x w η j k‖ ≤ (plan hd Q ε h).K.Bmax := by
  intro _ w η j k
  refine le_trans ?_ (one_le_reserve hd h)
  unfold bs D6.Bsl
  split
  · rw [Complex.norm_real, Real.norm_eq_abs]
    exact baseline_bound hd L₀ x w (D6.observed x L₀ p η.1) _
  · exact norm_zero.le.trans zero_le_one

end CritFPTAS.CA1V2J
