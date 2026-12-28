import CritFPTAS.RD13LDefs

/-!
# RD13 node proof: `n17_mono` ((N17)-R3 under score domination; the R2 weight-span adapter)
-/

noncomputable section

namespace CritFPTAS.RD13L.N

open Finset Real CritFPTAS.RD13L
open CritFPTAS.Probe2A5 (N17R3)

/-- (N17)-R3 passes to a score at most `k b₀ > 0` times the given one, at rate `c17/k` (`levels.md:249-253`). -/
theorem n17_mono_proof (d : ℕ) : N17MonoStmt d := by
  intro V _ _ P t Sp St _ μ Zw F F' k c17 C17 hμ hk hc hFF hN b₀ hb₀ w hw τ
  have hk0 := hk b₀ hb₀
  refine le_trans (sum_le_sum fun σ _ =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (hμ τ σ)) (hN b₀ hb₀ w hw τ)
  show c17 b₀ / k b₀ * F' b₀ w σ τ ≤ c17 b₀ * F b₀ w σ τ
  calc c17 b₀ / k b₀ * F' b₀ w σ τ ≤ c17 b₀ / k b₀ * (k b₀ * F b₀ w σ τ) :=
        mul_le_mul_of_nonneg_left (hFF b₀ hb₀ w hw σ τ) (div_nonneg (hc b₀ hb₀) hk0.le)
    _ = c17 b₀ * F b₀ w σ τ := by rw [← mul_assoc, div_mul_cancel₀ _ hk0.ne']

end CritFPTAS.RD13L.N
