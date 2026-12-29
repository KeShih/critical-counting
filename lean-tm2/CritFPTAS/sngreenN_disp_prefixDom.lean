import CritFPTAS.SCGreenInter

/-!
# SC-GREEN node [IM-DISP] `disp_prefixDom` (obligation `sngreen`, leaf node)

Frozen statement: `lean/CritFPTAS/SCGreenNodes.lean:145` (v2, sha256 `37140638…`), proved here as
`disp_prefixDom_proof` with the verbatim type of `disp_prefixDom`.

Source (walks.md line 3, "a uniform first slot among `d+1`"; `PrefixDom` docstring in
`SCGreenDefs`): the display law `disp` of the stopped walk from a vertex start has prefix-extension
masses `π(τ) ≤ d^{-(|τ|-1)}`, i.e. `PrefixDom … 1`.

Reused (exact names): `Walks.sum_disp_ext` (WalksDisp:36, the prefix masses equal `liveWt d τ`),
`Walks.disp_nonneg`, `Walks.mem_liveSet`, `Walks.liveWt` (WalksModel:59). Proof copied from the
compiled plan demo `scratch/sngreen/plan/sngreenN_disp_prefixDom_demo.lean`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS
namespace SCGreen

open Finset Walks SimpleGraph DeletionTree

section

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] {d : ℕ}

/-- **[IM-DISP] Vertex starts are prefix dominated** (v2). The display law `disp` of the stopped
walk from a vertex start has prefix-extension masses `π(τ) ≤ d^{-(|τ|-1)}` (walks.md line 3: "a
uniform first slot among `d+1`"; `sum_disp_ext`), i.e. `PrefixDom` with `c = 1`. -/
theorem disp_prefixDom_proof (hd : 1 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) (a : V) :
    PrefixDom G d a (liveSet G a) (disp G d) 1 := by
  refine ⟨zero_le_one, subset_rfl, fun l hl => disp_nonneg a hd hdeg hl, fun τ hτ => ?_⟩
  rw [sum_disp_ext a τ ((mem_liveSet G).1 hτ), one_mul]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  unfold liveWt
  split_ifs with h1
  · have : τ.length - 1 = 0 := by omega
    rw [this, pow_zero]
  · rw [show τ.length - 1 = (τ.length - 2) + 1 by omega, pow_succ]
    have h2 : ((d : ℝ) + 1)⁻¹ ≤ (d : ℝ)⁻¹ := inv_anti₀ hd0 (by linarith)
    have h3 : (0 : ℝ) ≤ ((d : ℝ)⁻¹) ^ (τ.length - 2) := by positivity
    calc ((d : ℝ) + 1)⁻¹ * ((d : ℝ)⁻¹) ^ (τ.length - 2)
        ≤ (d : ℝ)⁻¹ * ((d : ℝ)⁻¹) ^ (τ.length - 2) := mul_le_mul_of_nonneg_right h2 h3
      _ = ((d : ℝ)⁻¹) ^ (τ.length - 2) * (d : ℝ)⁻¹ := mul_comm _ _

end

end SCGreen
end CritFPTAS
