import CritFPTAS.SCN10Defs

/-!
# SCN10 node proof: `dv_hc`

Proves the frozen node `SCN10Nodes.dv_hc` (`proof/levels.md:133`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCN10

open Finset CritFPTAS.SCClock

section Static

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- `proof/levels.md:133`: hard-core entropy duality `E_ν F ≤ Ent_π g / π(g) + log E_π e^F`. -/
theorem dv_hc_proof {b : V → ℝ} (hb : ∀ v, 0 ≤ b v) (T : Finset V) (g : Finset V → ℝ)
    (hg : ∀ J, 0 ≤ g J) (hm : 0 < hcE G b T g) (F : Finset V → ℝ) :
    hcE G b T (fun J => g J * F J) / hcE G b T g ≤
      hcEnt G b T g / hcE G b T g + Real.log (hcE G b T (fun J => Real.exp (F J))) := by
  set Z := Zw G b T with hZ_def
  have hZ : 0 < Z := Zw_pos hb T
  set m := hcE G b T g with hm_def
  let μ : ↥(indepSets G T) → ℝ := fun J => (∏ v ∈ J.1, b v) / Z
  let ν : ↥(indepSets G T) → ℝ := fun J => μ J * g J.1 / m
  have hμ : ∀ J : ↥(indepSets G T), 0 ≤ μ J := fun J =>
    div_nonneg (prod_nonneg fun v _ => hb v) hZ.le
  have hν : ∀ J : ↥(indepSets G T), 0 ≤ ν J := fun J =>
    div_nonneg (mul_nonneg (hμ J) (hg J.1)) hm.le
  have hsum_μ : ∀ f : Finset V → ℝ, ∑ J : ↥(indepSets G T), μ J * f J.1 = hcE G b T f := by
    intro f
    dsimp only [μ]
    rw [Finset.sum_coe_sort (indepSets G T) (fun J => ((∏ v ∈ J, b v) / Z) * f J)]
    unfold hcE
    rw [sum_div]
    refine sum_congr rfl fun J _ => ?_
    rw [hZ_def]
    ring
  have hν1 : ∑ J : ↥(indepSets G T), ν J = 1 := by
    calc ∑ J : ↥(indepSets G T), ν J
        = (∑ J : ↥(indepSets G T), μ J * g J.1) / m := by
          dsimp only [ν]; rw [← sum_div]
      _ = m / m := by rw [hsum_μ g]
      _ = 1 := div_self hm.ne'
  have hac : ∀ J : ↥(indepSets G T), μ J = 0 → ν J = 0 := fun J h => by
    simp [ν, h]
  have hdv := SCProb.dv_gibbs ν μ (fun J => F J.1) hν hν1 hμ hac
  have hlhs : ∑ J : ↥(indepSets G T), ν J * F J.1 =
      hcE G b T (fun J => g J * F J) / m := by
    have hrew : ∀ J : ↥(indepSets G T), ν J * F J.1 = (μ J * (g J.1 * F J.1)) / m := by
      intro J; dsimp only [ν]; ring
    simp_rw [hrew]
    rw [← sum_div, hsum_μ (fun J => g J * F J)]
  have hkl : SCProb.kl ν μ = hcEnt G b T g / m := by
    unfold SCProb.kl
    have hterm : ∀ J : ↥(indepSets G T),
        ν J * Real.log (ν J / μ J) =
          (μ J * (g J.1 * Real.log (g J.1)) - μ J * g J.1 * Real.log m) / m := by
      intro J
      rcases (hμ J).eq_or_lt with h0 | hμpos
      · have hμ0 : μ J = 0 := h0.symm
        simp [ν, hμ0]
      · rcases (hg J.1).eq_or_lt with hg0 | hgpos
        · have hg0' : g J.1 = 0 := hg0.symm
          simp [ν, hg0']
        · have hdiv : ν J / μ J = g J.1 / m := by
            dsimp only [ν]
            field_simp [hμpos.ne', hm.ne']
          rw [hdiv, Real.log_div hgpos.ne' hm.ne']
          dsimp only [ν]
          ring
    simp_rw [hterm]
    rw [← sum_div, sum_sub_distrib, ← sum_mul, hsum_μ (fun J => g J * Real.log (g J)), hsum_μ g]
    unfold hcEnt
    rfl
  rw [hlhs, hkl, hsum_μ (fun J => Real.exp (F J))] at hdv
  exact hdv

end Static

end CritFPTAS.SCN10
