import CritFPTAS.SCAngSSM

/-!
# SC-ANG node `isAngTree_of_succ` (obligation `snang`)

Proof of the frozen statement `CritFPTAS.SCAng.isAngTree_of_succ` (`SCAngNodes.lean:184`, frozen v2,
sha256 `dcc81a52…` of `SCAngNodes.lean`, design log `reports/SCANG-design.md` §12, §13.3).
`may_assume`: none.

Proof (the reviewer's compiled `probe_shift_leaf`, `scratch/snangrev/Probe.lean`, copied): the three
interior fields of `IsAngTree d R` (depth `< R`) are the hypotheses at depth `< R + 1` (`omega`); a
depth-`R` node has depth `< R + 1`, so it follows the recursion `hrec`, and its value is an angle
`angF (act γ) _` with `0 ≤ act γ ≤ λ_c`, hence lies in `[0, A₀]` by `CriticalCounting.angF_nonneg`
and `SCAng.angF_le_A0` (`SCAngSSM`). The depth-`R+1` values are never used, so they are arbitrary.

No new hypotheses; the main theorem `isAngTree_of_succ` follows the node convention (§13.2), and
`isAngTree_of_succ_proof` is the same statement under the name requested by the workflow.
-/

open Finset CritFPTAS CritFPTAS.SCAng

namespace CritFPTAS.SCAng.N

/-- **Leaf shift** (node `isAngTree_of_succ`). CRIT-SSM-GEN row: "critical recurrence only within
the agreement depth, arbitrary values below". A recursion of depth `R+1` with activities in
`[0, λ_c]` and **arbitrary** real values at depth `R+1` is an angle tree of depth `R`: the live
leaf range `[0, A₀]` of `IsAngTree` costs one level and is not a restriction. -/
theorem isAngTree_of_succ {d R : ℕ} {act y : List (Fin d) → ℝ}
    (ha0 : ∀ γ : List (Fin d), γ.length < R + 1 → 0 ≤ act γ)
    (ha1 : ∀ γ : List (Fin d), γ.length < R + 1 → act γ ≤ lamc d)
    (hrec : ∀ γ : List (Fin d), γ.length < R + 1 →
      y γ = CriticalCounting.angF (act γ) (fun i => y (γ ++ [i]))) :
    IsAngTree d R act y where
  act_nonneg γ hγ := ha0 γ (by omega)
  act_le γ hγ := ha1 γ (by omega)
  recur γ hγ := hrec γ (by omega)
  leaf_nonneg γ hγ := by rw [hrec γ (by omega)]; exact CriticalCounting.angF_nonneg _ _
  leaf_le γ hγ := by
    rw [hrec γ (by omega)]; exact angF_le_A0 (ha0 γ (by omega)) (ha1 γ (by omega)) _

/-- The frozen statement of `isAngTree_of_succ`, verbatim, under the workflow name. -/
theorem isAngTree_of_succ_proof {d R : ℕ} {act y : List (Fin d) → ℝ}
    (ha0 : ∀ γ : List (Fin d), γ.length < R + 1 → 0 ≤ act γ)
    (ha1 : ∀ γ : List (Fin d), γ.length < R + 1 → act γ ≤ lamc d)
    (hrec : ∀ γ : List (Fin d), γ.length < R + 1 →
      y γ = CriticalCounting.angF (act γ) (fun i => y (γ ++ [i]))) :
    IsAngTree d R act y :=
  isAngTree_of_succ ha0 ha1 hrec

end CritFPTAS.SCAng.N
