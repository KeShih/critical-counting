import CritFPTAS.SCProbTele
import Mathlib.Data.Real.Basic

/-!
# snprob node `b22_check` (CONSUMER-CHECKS: the (B22) composition check of TELESCOPE)

Frozen statement: `CritFPTAS.SCProb.b22_check` (`SCProbNodes.lean:382`); `may_assume`: none.
Design: `formalization/reports/SCPROB-design.md` §11.4 and §12.

Proof: split on `M.Nonempty`.
* Nonempty: the first mark `g := M.min' h` satisfies `1 ≤ g ≤ n` (`hM`, `Finset.min'_mem`), and
  "no selected mark in the next `x` positions" is `x < g` (`Finset.lt_min'_iff`).  After `mul_sub`
  and `mul_ite` each summand is in the shape of `telescope_first` (`SCProbTele`), which gives
  `Σ_{h=1}^n … = K(g) − K∞` (the `g ≤ n` branch).
* Empty: both indicators are `1` for every `h`, every summand is `0`, and both sides are `K∞`.

Reused (exact names): `CritFPTAS.SCProb.telescope_first` (`SCProbTele`); Mathlib `Finset.min'_mem`,
`Finset.lt_min'_iff`, `Finset.mem_Icc`, `Finset.sum_congr`, `Finset.not_nonempty_iff_eq_empty`,
`mul_sub`, `mul_ite`.  No new mathematics: this node checks that (B22) is an instance of TELESCOPE.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCProb.N

open Finset Real

/-- (B22) summand, rewritten into the `telescope_first` shape, for a nonempty mark set with first
mark `g = M.min' hne`. -/
private theorem b22_check_summand (K : ℕ → ℝ) (Kinf : ℝ) (M : Finset ℕ) (hne : M.Nonempty)
    (h : ℕ) :
    (K h - Kinf) *
        ((if ∀ m ∈ M, h - 1 < m then (1 : ℝ) else 0) - (if ∀ m ∈ M, h < m then (1 : ℝ) else 0)) =
      (if h - 1 < M.min' hne then K h - Kinf else 0) -
        (if h < M.min' hne then K h - Kinf else 0) := by
  have hiff : ∀ x : ℕ, (∀ m ∈ M, x < m) ↔ x < M.min' hne := fun x => (M.lt_min'_iff hne).symm
  simp only [mul_sub, mul_ite, mul_one, mul_zero]
  exact congrArg₂ (· - ·) (if_congr (hiff _) rfl rfl) (if_congr (hiff _) rfl rfl)

/-- **(B22) composition check** (`telescope_first` with the source's `A_i(h)`): for selected marks
`M ⊆ {1,…,n}` (the horizon `n_i`), `A(h) = 𝟙[no mark in {1,…,h}]`, the first mark `g` (`∞` if
`M = ∅`) and `Δ(h) = K(h) − K(∞)`: `K(g) = K(∞) + Σ_{h=1}^{n} Δ(h)[A(h−1) − A(h)]`.
Source (`proof/placement.md:52–55`): "Write A_i(h) for the indicator of absence of selected marks
or wall marks at the next h positions, A_i(0)=1. … Let g be the next positive stop, infinity in its
absence. … K_Γ(g)=K_Γ(∞)+Σ_{h=1}^{n_i}Δ_Γ(h)[A_i(h−1)−A_i(h)]." -/
theorem b22_check (K : ℕ → ℝ) (Kinf : ℝ) (n : ℕ) (M : Finset ℕ) (hM : M ⊆ Icc 1 n) :
    (if h : M.Nonempty then K (M.min' h) else Kinf) =
      Kinf + ∑ h ∈ Icc 1 n, (K h - Kinf) *
        ((if ∀ m ∈ M, h - 1 < m then (1 : ℝ) else 0) - (if ∀ m ∈ M, h < m then (1 : ℝ) else 0)) := by
  by_cases hne : M.Nonempty
  · rw [dif_pos hne]
    have hgM : M.min' hne ∈ M := M.min'_mem hne
    have hg1 : 1 ≤ M.min' hne := (mem_Icc.1 (hM hgM)).1
    have hgn : M.min' hne ≤ n := (mem_Icc.1 (hM hgM)).2
    rw [sum_congr rfl fun h _ => b22_check_summand K Kinf M hne h,
      telescope_first K Kinf hg1, if_pos hgn]
    abel
  · rw [dif_neg hne]
    obtain rfl : M = ∅ := not_nonempty_iff_eq_empty.1 hne
    simp

/-- Alias of `N.b22_check` under the name requested by the prover task (same type, verbatim the
frozen statement `CritFPTAS.SCProb.b22_check`). -/
theorem b22_check_proof (K : ℕ → ℝ) (Kinf : ℝ) (n : ℕ) (M : Finset ℕ) (hM : M ⊆ Icc 1 n) :
    (if h : M.Nonempty then K (M.min' h) else Kinf) =
      Kinf + ∑ h ∈ Icc 1 n, (K h - Kinf) *
        ((if ∀ m ∈ M, h - 1 < m then (1 : ℝ) else 0) - (if ∀ m ∈ M, h < m then (1 : ℝ) else 0)) :=
  b22_check K Kinf n M hM

end CritFPTAS.SCProb.N
