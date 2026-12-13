import CriticalCounting.HardCore.Walk.Visits.Tail
import CriticalCounting.HardCore.Walk.Completion
import CriticalCounting.HardCore.Walk.HeatProof.Main

/-!
# (G1), proved for every graph of maximum degree at most d + 1, d ≥ 2 (Appendix C.1)

Paper, Appendix C.1:

> We need only `Σ_y G_j(x, y) ≤ C`, `G_j(x, y) ≤ C(1 + j)^{−2}`, `Σ_y G(x, y)² ≤ C log(2n)`. (G1)

`Walk/Completion.lean` (`G1_of_completion_tail`) derives (G1) for every graph of maximum degree
`≤ d + 1` from two Props for the regular completion `cube G d`: the restricted-visits tail
`RestrictedVisitsTail` and `HeatBound`. The first is now proved
(`Visits.restrictedVisitsTail`, any graph of maximum degree `≤ d + 1`, `d ≥ 2`), so (G1) holds
conditional only on `HeatBound (cube G d) d C` (`G1_of_heat`). The heat bound is proved for
every `(d+1)`-regular graph in `Walk/HeatProof/Main.lean` (`heatBound_regular_242`), and `cube G d`
is `(d+1)`-regular (`cube_degree`), so `G1_unconditional` states (G1) with no hypothesis beyond
`d ≥ 2` and maximum degree `≤ d + 1`, with explicit constants depending only on `d`.

## Deviations

* `d ≥ 2` (`Δ ≥ 3`) is the paper's standing scope (Scope paragraph, `d = Δ − 1 ≥ 2`); it is also
  necessary (restricted visits fail for cycles, `d = 1`).
-/

noncomputable section

open Finset Real

namespace CriticalCounting.HardCore.Walk.Visits

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ}

/-- **(G1) conditional only on the heat bound** for the regular completion. -/
theorem G1_of_heat (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) {C : ℝ} (hC : 0 ≤ C)
    (hheat : HeatBound (cube G d) d C) :
    (∀ j x, ∑ y, greenJ G d j x y ≤ ((d : ℝ) + 1) / d) ∧
    (∀ j x y, greenJ G d j x y ≤
      g1Const d (3 * exp 12 * (1 + 2 / (1 / (16 * (4 * (d : ℝ) + 5))))) C / ((j : ℝ) + 1) ^ 2) ∧
    (∀ x, ∑ y, green G d x y ^ 2 ≤
      2 * (3 * exp 12 * (1 + 2 / (1 / (16 * (4 * (d : ℝ) + 5))))) ^ 2 * ((d : ℝ) + 2) *
        log (2 * Fintype.card V)) :=
  G1_of_completion_tail (by omega) hdeg (by positivity) (by positivity) hC
    (restrictedVisitsTail hd fun p => (cube_degree hdeg p).le) hheat

/-- **(G1), unconditional** for every finite simple graph of maximum degree `≤ d + 1`, `d ≥ 2`:
`Σ_y G_j(x, y) ≤ (d+1)/d`, `G_j(x, y) ≤ C_d (1 + j)^{−2}` and `Σ_y G(x, y)² ≤ C'_d log(2n)`, with
`C_d = g1Const d (3e¹²(1 + 32(4d+5))) 242` and `C'_d = 2(3e¹²(1 + 32(4d+5)))²(d+2)`, depending only
on `d`. Composition of `G1_of_heat` (restricted visits, `restrictedVisitsTail`) with
`HeatProof.heatBound_regular_242` on the regular completion `cube G d`. -/
theorem G1_unconditional (hd : 2 ≤ d) (hdeg : ∀ v, G.degree v ≤ d + 1) :
    (∀ j x, ∑ y, greenJ G d j x y ≤ ((d : ℝ) + 1) / d) ∧
    (∀ j x y, greenJ G d j x y ≤
      g1Const d (3 * exp 12 * (1 + 2 / (1 / (16 * (4 * (d : ℝ) + 5))))) 242 / ((j : ℝ) + 1) ^ 2) ∧
    (∀ x, ∑ y, green G d x y ^ 2 ≤
      2 * (3 * exp 12 * (1 + 2 / (1 / (16 * (4 * (d : ℝ) + 5))))) ^ 2 * ((d : ℝ) + 2) *
        log (2 * Fintype.card V)) :=
  G1_of_heat hd hdeg (by norm_num) (HeatProof.heatBound_regular_242 hd (cube_degree hdeg))

end CriticalCounting.HardCore.Walk.Visits
