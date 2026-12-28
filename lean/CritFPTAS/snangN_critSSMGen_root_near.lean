import CritFPTAS.SCAngSSM

/-!
# SC-ANG node `critSSMGen_root_near` (obligation `snang`)

Proof of the frozen statement `CritFPTAS.SCAng.critSSMGen_root_near` (`SCAngNodes.lean:198`, frozen
v2, sha256 `dcc81a52…` of `SCAngNodes.lean`, design log `reports/SCANG-design.md` §12.5, §13.3).
`may_assume`: none.

Proof (template: `critSSMGen_root`, `SCAngSSM`): the constant `C` is the one of `critSSMGen_near`
(every critical angle tree of depth `R` has root angle within `C/√(R+1)` of `y_*`). The root map
`angF λ` on `k` slots is `1`-Lipschitz from `ℓ¹` (`root_lip`), so comparing the `k` subtree roots
`ys j []` with the constant inputs `y_*` costs at most `∑_j C/√(R+1) = k · C/√(R+1)`.

No new hypotheses; the main theorem `critSSMGen_root_near` follows the node convention (§13.2), and
`critSSMGen_root_near_proof` is the same statement under the name requested by the workflow.
-/

open Finset CritFPTAS CritFPTAS.SCAng

namespace CritFPTAS.SCAng.N

/-- **Near the fixed point at a root of any degree** (node `critSSMGen_root_near`; for the first
line of chain (R1), roots of degree `d+1`). CRIT-SSM-GEN row: "roots of degree d+1, critical
recurrence only within the agreement depth, arbitrary values below". arms.md (A5): "the
undetermined depth-`R` inputs change the answer by at most `C/√R` by critical angular contraction."
A root of activity `λ ≥ 0` with `k` subtrees, each critical within depth `R`, has angle within
`k · C/√(R+1)` of the root angle with all `k` inputs at the fixed point `y_*`. -/
theorem critSSMGen_root_near {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k R : ℕ) (lam : ℝ), 0 ≤ lam →
      ∀ (acts ys : Fin k → List (Fin d) → ℝ), (∀ j, IsAngTree d R (acts j) (ys j)) →
        (∀ j, ∀ γ : List (Fin d), γ.length < R → acts j γ = lamc d) →
          |CriticalCounting.angF lam (fun j => ys j []) -
            CriticalCounting.angF lam (fun _ : Fin k => am_y0 d)| ≤ k * (C / Real.sqrt (R + 1)) := by
  obtain ⟨C, hC, hnear⟩ := critSSMGen_near hd
  refine ⟨C, hC, fun k R lam hl0 acts ys h hact => ?_⟩
  refine le_trans (root_lip hl0 (fun j => ys j []) (fun _ => am_y0 d)) ?_
  calc ∑ j, |ys j [] - am_y0 d| ≤ ∑ _j : Fin k, C / Real.sqrt (R + 1) :=
        sum_le_sum fun j _ => hnear R (acts j) (ys j) (h j) (hact j)
    _ = k * (C / Real.sqrt (R + 1)) := by simp

/-- The frozen statement of `critSSMGen_root_near`, verbatim, under the workflow name. -/
theorem critSSMGen_root_near_proof {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k R : ℕ) (lam : ℝ), 0 ≤ lam →
      ∀ (acts ys : Fin k → List (Fin d) → ℝ), (∀ j, IsAngTree d R (acts j) (ys j)) →
        (∀ j, ∀ γ : List (Fin d), γ.length < R → acts j γ = lamc d) →
          |CriticalCounting.angF lam (fun j => ys j []) -
            CriticalCounting.angF lam (fun _ : Fin k => am_y0 d)| ≤ k * (C / Real.sqrt (R + 1)) :=
  critSSMGen_root_near hd

end CritFPTAS.SCAng.N
