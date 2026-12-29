import CritFPTAS.SCTiesDefs

/-!
# SC-TIES node proof: `rootHit_shape_cs` (`ties.md:58`)
-/

noncomputable section

namespace CritFPTAS.SCTies.N

open Finset

/-- Per-shape receiving-root `L²` interpolation and Cauchy–Schwarz bound (`ties.md:58`). -/
theorem rootHit_shape_cs_proof : RootHitShapeStmt := by
  intro Child P _ _ Ch c₀ hc₀ W inc Sup L1₀ Z BW hW0 hinc0 hSup0 hL10 hZ0 hBW0 hSup hL1 hWsq
  have hprod_le : ∀ p : P, ∏ c ∈ Ch, inc c p ≤ inc c₀ p * ∏ c ∈ Ch.erase c₀, Sup c := by
    intro p
    rw [← Finset.mul_prod_erase Ch (fun c => inc c p) hc₀]
    refine mul_le_mul_of_nonneg_left ?_ (hinc0 c₀ hc₀ p)
    exact Finset.prod_le_prod₀ (fun c hc => hinc0 c (mem_of_mem_erase hc) p)
      (fun c hc => hSup c (mem_of_mem_erase hc) p)
  have hstep1 : ∑ p : P, W p * (∏ c ∈ Ch, inc c p) ≤
      (∏ c ∈ Ch.erase c₀, Sup c) * ∑ p : P, W p * inc c₀ p := by
    rw [mul_sum]
    refine sum_le_sum fun p _ => ?_
    calc W p * (∏ c ∈ Ch, inc c p)
        ≤ W p * (inc c₀ p * ∏ c ∈ Ch.erase c₀, Sup c) :=
          mul_le_mul_of_nonneg_left (hprod_le p) (hW0 p)
      _ = (∏ c ∈ Ch.erase c₀, Sup c) * (W p * inc c₀ p) := by ring
  have hcs : ∑ p : P, W p * inc c₀ p ≤
      Real.sqrt (∑ p : P, W p ^ 2) * Real.sqrt (∑ p : P, inc c₀ p ^ 2) :=
    Real.sum_mul_le_sqrt_mul_sqrt univ W (fun p => inc c₀ p)
  have hinc_sq : ∑ p : P, inc c₀ p ^ 2 ≤ Sup c₀ * (L1₀ * Z) := by
    calc ∑ p : P, inc c₀ p ^ 2
        = ∑ p : P, inc c₀ p * inc c₀ p := sum_congr rfl fun p _ => sq _
      _ ≤ ∑ p : P, Sup c₀ * inc c₀ p :=
          sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hSup c₀ hc₀ p) (hinc0 c₀ hc₀ p)
      _ = Sup c₀ * ∑ p : P, inc c₀ p := (mul_sum _ _ _).symm
      _ ≤ Sup c₀ * (L1₀ * Z) := mul_le_mul_of_nonneg_left hL1 (hSup0 c₀ hc₀)
  have hsqrt_le : Real.sqrt (∑ p : P, W p ^ 2) * Real.sqrt (∑ p : P, inc c₀ p ^ 2) ≤
      Real.sqrt (Sup c₀ * L1₀ * Z * BW) := by
    calc Real.sqrt (∑ p : P, W p ^ 2) * Real.sqrt (∑ p : P, inc c₀ p ^ 2)
        ≤ Real.sqrt BW * Real.sqrt (Sup c₀ * (L1₀ * Z)) :=
          mul_le_mul (Real.sqrt_le_sqrt hWsq) (Real.sqrt_le_sqrt hinc_sq)
            (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      _ = Real.sqrt (Sup c₀ * (L1₀ * Z)) * Real.sqrt BW := mul_comm _ _
      _ = Real.sqrt (Sup c₀ * (L1₀ * Z) * BW) :=
          (Real.sqrt_mul (mul_nonneg (hSup0 c₀ hc₀) (mul_nonneg hL10 hZ0)) BW).symm
      _ = Real.sqrt (Sup c₀ * L1₀ * Z * BW) := by ring_nf
  have hprod_nn : 0 ≤ ∏ c ∈ Ch.erase c₀, Sup c :=
    prod_nonneg fun c hc => hSup0 c (mem_of_mem_erase hc)
  exact hstep1.trans (mul_le_mul_of_nonneg_left (hcs.trans hsqrt_le) hprod_nn)

end CritFPTAS.SCTies.N
