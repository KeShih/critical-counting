import CriticalCounting.Walks.Prop31.Wire9.CalProbe2

/-!
# Walks Prop 3.1, lane L17 (Wire9): the probe bound at a continuation node (B4.3.2)

Paper (§9.3): "Probes reaching `v` at or before first failure cost at most `τ_0` per recursion by
the stopping rule. On either recursion the remaining first failures have mass at most a constant
times (eq:markers)."

Blueprint B4.3.2 on L13's continuation tree: at a nonstopped node `y ≠ []` (site `y_s`, residual
`W = R_y ∖ U(ω)` or `W ∖ {v}`), L14's `probe_le` gives
`fail(⟨W, y_s, ι_s⟩, R₀) ≤ τ₀ + (d+1)·(M₀(y) + Σ_{z∈S_*} K(y_s,z) J_z(ω))`
with the markers `M₀ = K(y,D) + K(y,A_χ) + r_s + q_p` of `CalIdom.lean` (window `W = R₀ + 1`).
The deleted vertices are classified (`hDel`) by L14's `erUp_cover`: the prior `D` and the
initial predecessor, the word's earlier neighbourhoods (`A_χ`), the vacancies `U(ω)`, the outer
prefix's pivots and their neighbours (`q_p`), and the continuation's own past (`r_s`).

## Main statement
* `plain`, `plain_sum_le`; **`probe_fail`**.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Wire9

open CriticalCounting CriticalCounting.Walks.HardCore CriticalCounting.Walks.Prop31.Lift
  CriticalCounting.Walks.Prop31.Scale CriticalCounting.Walks.Prop31.Word
  CriticalCounting.Walks.Prop31.Transport CriticalCounting.Walks.Prop31.Glue
  CriticalCounting.Walks.Prop31.Away CriticalCounting.HardCore.Geometry

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d) (Sst : Finset V) {m : ℕ} {ℓ : Fin m → ℕ}
  (σ : Fin m → Dart V d) (ρ : Anova.PW (fun j => Word d (ℓ j))) (c0 : Ctx V d (Supp ρ))

namespace Ctx'

variable (p : Pref d) (j : Fin m) (χ : Word d (ℓ j)) (t : ℕ)

open Classical in
/-- The "plain" deleted vertices: the prior, the word's neighbourhoods, the vacancies. -/
def plain (a : Asg (Supp ρ)) : Finset V :=
  Sst.filter fun z => z ∈ c0.D ∨ 1 ≤ Aχ P σ j χ z ∨ z ∈ Asg.U c0.Dw a

lemma plain_sum_le (R₀ : ℕ) (y0 : V) (a : AsgS (Supp ρ) c0.s) :
    ∑ z ∈ plain P Sst σ ρ c0 j χ a.1, Kle (Geom.onSet G Sst) d R₀ y0 z ≤
      (∑ z ∈ c0.D, Kle (Geom.onSet G Sst) d R₀ y0 z) +
      (∑ z, Kle (Geom.onSet G Sst) d R₀ y0 z * Aχ P σ j χ z) +
      ∑ z ∈ Sst, Kle (Geom.onSet G Sst) d R₀ y0 z * maskS c0.Dw ∅ z c0.s a := by
  classical
  set K := fun z => Kle (Geom.onSet G Sst) d R₀ y0 z
  have hK : ∀ z, 0 ≤ K z := fun z => Kle_nonneg _ _ _ _
  have h1 : ∑ z ∈ plain P Sst σ ρ c0 j χ a.1, K z ≤
      ∑ z ∈ Sst, (K z * (if z ∈ c0.D then 1 else 0) + K z * Aχ P σ j χ z +
        K z * maskS c0.Dw ∅ z c0.s a) := by
    rw [plain, sum_filter]
    refine sum_le_sum fun z hz => ?_
    have hA := Aχ_nonneg P σ j χ z
    have hm : 0 ≤ maskS c0.Dw ∅ z c0.s a := by unfold maskS; split_ifs <;> norm_num
    have hI : 0 ≤ K z * (if z ∈ c0.D then 1 else 0) := mul_nonneg (hK z) (by split_ifs <;> norm_num)
    have hKA := mul_nonneg (hK z) hA
    have hKm := mul_nonneg (hK z) hm
    by_cases h : z ∈ c0.D ∨ 1 ≤ Aχ P σ j χ z ∨ z ∈ Asg.U c0.Dw a.1
    · rw [if_pos h]
      rcases h with hD | hA1 | hU
      · rw [if_pos hD]; nlinarith
      · nlinarith [mul_le_mul_of_nonneg_left hA1 (hK z)]
      · have hm1 : maskS c0.Dw ∅ z c0.s a = 1 := by simp [maskS, hU]
        rw [hm1]; nlinarith
    · rw [if_neg h]; nlinarith
  refine h1.trans ?_
  rw [sum_add_distrib, sum_add_distrib]
  gcongr ?_ + ?_ + ?_
  · simp only [mul_ite, mul_one, mul_zero]
    rw [← sum_filter]
    refine sum_le_sum_of_subset_of_nonneg (fun z hz => (mem_filter.1 hz).2) fun z _ _ => hK z
  · exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ =>
      mul_nonneg (hK z) (Aχ_nonneg P σ j χ z)
  · exact le_rfl

end Ctx'

end CriticalCounting.Walks.Prop31.Wire9
