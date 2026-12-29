import CritFPTAS.SCProbTilt
import CritFPTAS.SCProbDefs

/-!
# SCPROB node `hbRes_hcMu` (TILT-HC, residual)

Node file of the parallel proving plan (`formalization/reports/SCPROB-design.md` §12): the frozen
statement `CritFPTAS.SCProb.hbRes_hcMu` (`SCProbNodes.lean:162`), proved here as
`CritFPTAS.SCProb.N.hbRes_hcMu` (plan convention §12.2) and, under the name requested by the
prover task, `CritFPTAS.SCProb.N.hbRes_hcMu_proof`.  `may_assume`: none.

Proof: write `W = hcWeight G lam` and `N = Σ_τ W τ`.  From `0 < hcMu G lam σ = W σ / N` and
`W ≥ 0` we get `W σ > 0` and `N > 0`; hence `occSet σ` is independent and `N` cancels from the
heat-bath ratio (`add_div`, `div_div_div_cancel_right₀`).  The two neighbours of `σ` at
`z` have occupied sets `insert z (occSet σ)` and `(occSet σ).erase z`.
* `σ z = true`: `W(σ^{z→1}) = W σ = λ_z · ∏_{(occSet σ)∖z} λ` (`Finset.mul_prod_erase`),
  `W(σ^{z→0}) = ∏_{(occSet σ)∖z} λ > 0` (subsets of independent sets are independent), the ratio is
  `λ_z/(1+λ_z)`, and the indicator is `1` since `z ∈ occSet σ` and `occSet σ` is independent.
* `σ z = false`: `W(σ^{z→0}) = W σ = ∏_{occSet σ} λ > 0`; `W(σ^{z→1}) = λ_z · W σ`
  (`Finset.prod_insert`) if no neighbour of `z` is occupied (then `insert z (occSet σ)` is
  independent), and `0` otherwise.

Reused: `CritFPTAS.SCProb.hbRes` (`SCProbTilt`), `CritFPTAS.SCProb.hcMu`, `hcWeight`, `occSet`
(`SCProbDefs`), `CritFPTAS.IsIndep` (`PartitionFunction`); Mathlib `div_pos_iff`,
`add_div`, `div_div_div_cancel_right₀`, `mul_div_mul_right`, `Finset.prod_insert`,
`Finset.mul_prod_erase`, `Finset.prod_nonneg`, `Function.update_eq_self`, `Function.update_apply`,
`SimpleGraph.irrefl`, `SimpleGraph.Adj.symm`.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCProb.N

open Finset Real
open CritFPTAS.SCProb

section TiltHC

variable {Z : Type*} [Fintype Z] [DecidableEq Z]

/-- Occupying `z`: `occSet (σ^{z→1}) = insert z (occSet σ)`. -/
theorem hbRes_hcMu_occSet_update_true (σ : Z → Bool) (z : Z) :
    occSet (Function.update σ z true) = insert z (occSet σ) := by
  ext x
  by_cases h : x = z
  · subst h; simp [occSet]
  · simp [occSet, Function.update_apply, h]

/-- Vacating `z`: `occSet (σ^{z→0}) = (occSet σ).erase z`. -/
theorem hbRes_hcMu_occSet_update_false (σ : Z → Bool) (z : Z) :
    occSet (Function.update σ z false) = (occSet σ).erase z := by
  ext x
  by_cases h : x = z
  · subst h; simp [occSet]
  · simp [occSet, Function.update_apply, h]

/-- Subsets of independent sets are independent. -/
theorem hbRes_hcMu_isIndep_mono (G : SimpleGraph Z) [DecidableRel G.Adj] {I J : Finset Z}
    (h : J ⊆ I) (hI : IsIndep G I) : IsIndep G J :=
  fun x hx y hy => hI x (h hx) y (h hy)

/-- `insert z I` is independent iff `I` is and no vertex of `I` is adjacent to `z`. -/
theorem hbRes_hcMu_isIndep_insert (G : SimpleGraph Z) [DecidableRel G.Adj] (z : Z)
    (I : Finset Z) :
    IsIndep G (insert z I) ↔ IsIndep G I ∧ ∀ w ∈ I, ¬ G.Adj z w := by
  constructor
  · intro h
    exact ⟨hbRes_hcMu_isIndep_mono G (Finset.subset_insert z I) h,
      fun w hw => h z (Finset.mem_insert_self z I) w (Finset.mem_insert_of_mem hw)⟩
  · rintro ⟨hI, hz⟩ x hx y hy hxy
    rw [Finset.mem_insert] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · rw [hx, hy] at hxy; exact G.irrefl hxy
    · rw [hx] at hxy; exact hz y hy hxy
    · rw [hy] at hxy; exact hz x hx hxy.symm
    · exact hI x hx y hy hxy

/-- **TILT-HC, residual**: at every feasible configuration of the hard-core Gibbs measure, the
heat-bath residual `hbRes μ z` of TILT-CORE is the hard-core residual of (K3),
`D_z = σ_z − λ_z/(1+λ_z) ∏_{w∼z}(1−σ_w)`.
Source (`proof/projection.md:56`): "(I−P_z)h = D_z(h(1)−h(0)), using zero when an occupied neighbor
forbids a flip".  The right-hand side is literally `SCAn.Poisson.hcD G lam z (occSet σ)`
(`SCAnPoisson.lean:379`, not in the root yet). -/
theorem hbRes_hcMu (G : SimpleGraph Z) [DecidableRel G.Adj] (lam : Z → ℝ) (hlam : ∀ z, 0 ≤ lam z)
    (σ : Z → Bool) (hσ : 0 < hcMu G lam σ) (z : Z) :
    hbRes (hcMu G lam) z σ = (if σ z then 1 else 0) -
      lam z / (1 + lam z) * (if ∀ w ∈ occSet σ, ¬ G.Adj z w then 1 else 0) := by
  -- nonnegativity of the weights, positivity of `W σ` and of the normalizer
  have hW0 : ∀ τ, 0 ≤ hcWeight G lam τ := fun τ => by
    unfold hcWeight
    split_ifs
    · exact Finset.prod_nonneg fun x _ => hlam x
    · exact le_rfl
  have hpos : 0 < hcWeight G lam σ ∧ 0 < ∑ τ, hcWeight G lam τ := by
    unfold hcMu at hσ
    rcases div_pos_iff.1 hσ with h | h
    · exact h
    · exact absurd h.1 (not_lt.2 (hW0 σ))
  obtain ⟨hWσ, hN⟩ := hpos
  -- the normalizer cancels from the heat-bath ratio
  have hratio : hcMu G lam (Function.update σ z true) /
      (hcMu G lam (Function.update σ z true) + hcMu G lam (Function.update σ z false)) =
      hcWeight G lam (Function.update σ z true) /
      (hcWeight G lam (Function.update σ z true) + hcWeight G lam (Function.update σ z false)) := by
    unfold hcMu
    rw [← add_div, div_div_div_cancel_right₀ hN.ne']
  -- `occSet σ` is independent and `W σ = ∏_{occSet σ} λ`
  have hind : IsIndep G (occSet σ) := by
    by_contra h
    unfold hcWeight at hWσ
    rw [if_neg h] at hWσ
    exact lt_irrefl 0 hWσ
  have hWσ' : hcWeight G lam σ = ∏ x ∈ occSet σ, lam x := by
    unfold hcWeight
    rw [if_pos hind]
  -- the ratio `λ P / (λ P + P) = λ/(1+λ)` for `P ≠ 0`
  have hlamratio : ∀ P : ℝ, P ≠ 0 → lam z * P / (lam z * P + P) = lam z / (1 + lam z) := by
    intro P hP
    rw [show lam z * P + P = (1 + lam z) * P by ring, mul_div_mul_right _ _ hP]
  unfold hbRes
  rw [hratio]
  cases hz : σ z
  · -- `σ z = false`
    have hupd : Function.update σ z false = σ := by
      rw [← hz]; exact Function.update_eq_self z σ
    have hzn : z ∉ occSet σ := by simp [occSet, hz]
    rw [hupd, hWσ']
    rw [hWσ'] at hWσ
    by_cases hc : ∀ w ∈ occSet σ, ¬ G.Adj z w
    · have hWp : hcWeight G lam (Function.update σ z true) = lam z * ∏ x ∈ occSet σ, lam x := by
        unfold hcWeight
        rw [hbRes_hcMu_occSet_update_true,
          if_pos ((hbRes_hcMu_isIndep_insert G z (occSet σ)).2 ⟨hind, hc⟩),
          Finset.prod_insert hzn]
      rw [hWp, if_pos hc, hlamratio _ hWσ.ne']
      simp
    · have hWp : hcWeight G lam (Function.update σ z true) = 0 := by
        unfold hcWeight
        rw [hbRes_hcMu_occSet_update_true,
          if_neg (fun h => hc ((hbRes_hcMu_isIndep_insert G z (occSet σ)).1 h).2)]
      rw [hWp, if_neg hc]
      simp
  · -- `σ z = true`
    have hupd : Function.update σ z true = σ := by
      rw [← hz]; exact Function.update_eq_self z σ
    have hzin : z ∈ occSet σ := by simp [occSet, hz]
    have hc : ∀ w ∈ occSet σ, ¬ G.Adj z w := fun w hw => hind z hzin w hw
    have hWm : hcWeight G lam (Function.update σ z false) = ∏ x ∈ (occSet σ).erase z, lam x := by
      unfold hcWeight
      rw [hbRes_hcMu_occSet_update_false,
        if_pos (hbRes_hcMu_isIndep_mono G (Finset.erase_subset z (occSet σ)) hind)]
    have hsplit : ∏ x ∈ occSet σ, lam x = lam z * ∏ x ∈ (occSet σ).erase z, lam x :=
      (Finset.mul_prod_erase (occSet σ) lam hzin).symm
    have hQ : (∏ x ∈ (occSet σ).erase z, lam x) ≠ 0 := by
      intro h0
      rw [hWσ', hsplit, h0, mul_zero] at hWσ
      exact lt_irrefl 0 hWσ
    rw [hupd, hWσ', hWm, hsplit, if_pos hc, hlamratio _ hQ]
    simp

/-- `hbRes_hcMu` under the name requested by the prover task (same frozen statement). -/
theorem hbRes_hcMu_proof (G : SimpleGraph Z) [DecidableRel G.Adj] (lam : Z → ℝ)
    (hlam : ∀ z, 0 ≤ lam z) (σ : Z → Bool) (hσ : 0 < hcMu G lam σ) (z : Z) :
    hbRes (hcMu G lam) z σ = (if σ z then 1 else 0) -
      lam z / (1 + lam z) * (if ∀ w ∈ occSet σ, ¬ G.Adj z w then 1 else 0) :=
  hbRes_hcMu G lam hlam σ hσ z

end TiltHC

end CritFPTAS.SCProb.N
