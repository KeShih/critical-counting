import CritFPTAS.SCAngSSM

/-!
# SC-ANG node `critSSMGen_tc_cmp` (obligation `snang`)

Proof of the frozen statement `CritFPTAS.SCAng.critSSMGen_tc_cmp` (`SCAngNodes.lean:214`, frozen v2,
sha256 `dcc81a52…` of `SCAngNodes.lean`, design log `reports/SCANG-design.md` §12.5, §13.3).
`may_assume`: none.

Proof (the reviewer's compiled `probe_tc_full`, `scratch/snangrev/Probe.lean`, with
`act := fun _ => lamc d`):
* `critSSMGen_near` (`SCAngSSM`) on the comparison tree `y'` (all activities `λ_c`) gives
  `|y'[] − y_*| ≤ C/√(R+1)`;
* `critSSMGen_tc` (`SCAngSSM`) with activities `λ_c`, the recursion of `y` (hypothesis) and of `y'`
  (`IsAngTree.recur`) off `S`, the agreement at unstopped depth-`R` nodes, and `B = A₀`: on `S`
  both `y` (hypothesis) and `y'` (`IsAngTree.range`, depths `≤ R`) lie in `[0, A₀]`, so
  `|y σ − y' σ| ≤ A₀`; hence `|y[] − y'[]| ≤ A₀ √(∑_{σ∈S} d^{-|σ|})`;
* the triangle inequality `abs_sub_le`.

No new hypotheses. The main theorem `critSSMGen_tc_cmp` follows the node convention (§13.2), and
`critSSMGen_tc_cmp_proof` is the same statement under the name requested by the workflow.
-/

open Finset CritFPTAS CritFPTAS.SCAng

namespace CritFPTAS.SCAng.N

/-- **TC given the comparison tree** (node `critSSMGen_tc_cmp`; SPINCORE M-3). arms.md (A5): "With
the earlier obstructions replaced by the fixed point, the undetermined depth-`R` inputs change the
answer by at most `C/√R` by critical angular contraction. Restore the original obstruction inputs
up to depth `R`. Each row contracts the mean squared change of its inputs by the squared angular
gradient bound. Hence the change is at most `C√Pr(obstruction by R)`." Here `y'` is a critical
angle tree of depth `R` (the comparison tree), `y` follows the critical recursion off the first
discrepancies `S`, agrees with `y'` at the unstopped depth-`R` nodes and is live-range valued on `S`:
`|y[] − y_*| ≤ C/√(R+1) + A₀ √(∑_{σ∈S} d^{-|σ|})`. -/
theorem critSSMGen_tc_cmp {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℕ) (y y' : List (Fin d) → ℝ) (S : Finset (List (Fin d))),
      PrefixFree S → (∀ σ ∈ S, σ.length ≤ R) →
      IsAngTree d R (fun _ => lamc d) y' →
      (∀ γ : List (Fin d), γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
        y γ = CriticalCounting.angF (lamc d) (fun i => y (γ ++ [i]))) →
      (∀ γ : List (Fin d), γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) → y γ = y' γ) →
      (∀ σ ∈ S, 0 ≤ y σ ∧ y σ ≤ am_A0 d) →
        |y [] - am_y0 d| ≤ C / Real.sqrt (R + 1) +
          am_A0 d * Real.sqrt (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length) := by
  obtain ⟨C, hC, hnear⟩ := critSSMGen_near hd
  refine ⟨C, hC, fun R y y' S hS hSR hy' hrec hleaf hSy => ?_⟩
  -- the comparison tree is near the fixed point
  have h1 : |y' [] - am_y0 d| ≤ C / Real.sqrt (R + 1) := hnear R _ y' hy' (fun _ _ => rfl)
  -- restoring the obstructions costs at most `A₀ √(stopped mass)`
  have h2 : |y [] - y' []| ≤ am_A0 d * Real.sqrt (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length) :=
    critSSMGen_tc hd R (fun _ => lamc d) y y' S hS hSR
      (fun _ _ _ => ⟨(lamc_pos hd).le, le_rfl⟩)
      (fun γ hγ hγS => ⟨hrec γ hγ hγS, hy'.recur γ hγ⟩) hleaf
      (B := am_A0 d) (fun σ hσ => by
        have hr := hy'.range σ (hSR σ hσ)
        have hs := hSy σ hσ
        rw [abs_le]; constructor <;> linarith [hr.1, hr.2, hs.1, hs.2])
  calc |y [] - am_y0 d| ≤ |y [] - y' []| + |y' [] - am_y0 d| := abs_sub_le _ _ _
    _ ≤ _ := by linarith

/-- `critSSMGen_tc_cmp` under the name requested by the workflow (same statement, verbatim). -/
theorem critSSMGen_tc_cmp_proof {d : ℕ} (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (R : ℕ) (y y' : List (Fin d) → ℝ) (S : Finset (List (Fin d))),
      PrefixFree S → (∀ σ ∈ S, σ.length ≤ R) →
      IsAngTree d R (fun _ => lamc d) y' →
      (∀ γ : List (Fin d), γ.length < R → (∀ σ ∈ S, ¬ σ <+: γ) →
        y γ = CriticalCounting.angF (lamc d) (fun i => y (γ ++ [i]))) →
      (∀ γ : List (Fin d), γ.length = R → (∀ σ ∈ S, ¬ σ <+: γ) → y γ = y' γ) →
      (∀ σ ∈ S, 0 ≤ y σ ∧ y σ ≤ am_A0 d) →
        |y [] - am_y0 d| ≤ C / Real.sqrt (R + 1) +
          am_A0 d * Real.sqrt (∑ σ ∈ S, ((d : ℝ)⁻¹) ^ σ.length) :=
  critSSMGen_tc_cmp hd

end CritFPTAS.SCAng.N
