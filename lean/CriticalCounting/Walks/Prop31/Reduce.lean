import CriticalCounting.Walks.Prop31.Scale.All
import CriticalCounting.Walks.Prop31.Lift.All
import CriticalCounting.Walks.Cost.HCHeadline

/-!
# Walks/Prop31/Reduce: Proposition 3.1 and the hard-core time bound from Proposition 6.1

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §§4–6.

This module only composes results proved in the lanes of the Prop 3.1 campaign:

* `Scale.prop31_of_I41` (§4: projections via `Top.prop31_of_scaleTail`, one scale via `Scale.oneScale`,
  the path bound `Scale.i51` discharged by `Geom.pathBound_words_I51`): Lemma 4.1 for every open
  neighbourhood of the box implies `Prop31 d`;
* `Lift.lemma41_of_prop61` (§6: difference coordinates, the induction (eq:induction), the functional
  calculus of `FC`): Proposition 6.1 implies Lemma 4.1 for every open neighbourhood of the box.

Hence everything rests on `Lift.Prop61 d` (Proposition 6.1, "One added word"), which §§7–9 prove.
The theorems below are conditional on `Lift.Prop61`, which is proved in `Final.prop61`; the
unconditional versions are `Final.prop31` and `Final.hcAlgM_quasipoly_unconditional`.
-/

namespace CriticalCounting.Walks.Prop31

open CriticalCounting.Walks.HardCore CriticalCounting.Ising.Cost

/-- **Proposition 3.1 from Proposition 6.1** (`d ≥ 2`, i.e. `Δ ≥ 3`). -/
theorem prop31_of_prop61 {d : ℕ} (hd : 2 ≤ d) (h61 : Lift.Prop61 d) : Prop31 d :=
  Scale.prop31_of_I41 hd fun U hU hbox => Lift.lemma41_of_prop61 hd h61 U hU hbox

/-- **The hard-core quasipolynomial time bound from Proposition 6.1**: `Cost.hcAlgM_quasipoly` with its
hypothesis `Prop31 (Δ − 1)` discharged through `prop31_of_prop61`. -/
theorem hcAlgM_quasipoly_of_prop61 {Δ : ℕ} (hΔ : 3 ≤ Δ) (h61 : Lift.Prop61 (Δ - 1)) :
    ∃ (C' : ℝ) (K' : ℕ), ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ Δ) → ∀ ε : ℚ, 0 < ε → ε < 1 →
        (Cost.hcAlgM G Δ ε).val = Alg.hcAlg G Δ ε ∧
        ((Cost.hcAlgM G Δ ε).time : ℝ) ≤
          Real.exp (C' * (1 + Real.log ((n + 2) / (ε : ℝ))) ^ K') + Cost.tAccQ (sizeQ ε) :=
  Cost.hcAlgM_quasipoly hΔ (prop31_of_prop61 (by omega) h61)

end CriticalCounting.Walks.Prop31
