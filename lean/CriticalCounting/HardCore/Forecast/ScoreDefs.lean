import CriticalCounting.HardCore.Forecast.Slot
import CriticalCounting.HardCore.Forecast.ScoredRoots

/-!
Integration notes (review). Definitions only: no theorems, no cost model. priorScore P H w t = Σ_{y ∈ H ∪ (V \ t.S)} w y on a live slot, i.e. the permanent prior together with every site erased along the static path (the current pivot is not erased), and 0 on the dead slot. testedScore P H w δ t is true iff priorScore ≤ charge w H + δ. Ties are tested, and the dead slot is tested iff δ ≥ −charge w H. intensity J μ y = Σ_j Σ_a μ_j(a)·1[y ∈ J_j(a)] = Σ_j Pr_j[y ∈ J_j]. This is the sum over types, not the average, and it equals ProductChord.profile of the indicator family. w is a single site-additive weight, e.g. Scored.Certificate.w. Green-profile scores (Σ_j G(x,A_j), sup-profiles of priors) cannot be expressed here. Consumers: SlotGeometry.raw_hit and raw_missed. testedScore is meant as the `tested` argument of RawPulse.raw_column. With H the Allowed prior of AllStart and δ = γ+1 it matches the slack between ColumnStep's band(q+1) and Grades' band(q+1)+(γ+1). That glue is not written. Contributed through the Dot handoff resumed-forecast-20261213/hc-slot-geometry.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-slot-geometry, file ScoreDefs.lean (sha256 fbeac463...); rechecked here.
-/

noncomputable section
namespace CriticalCounting.ForecastSwap.LiftedPulse
open Finset ForecastLayers.Dyadic.Branch.Physical
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ} (P : PortNumbering G d)
  (H : Finset V) (w : V → ℝ) {m : ℕ} {Ω : Fin m → Type*}

def priorScore (t : Slot P) : ℝ :=
  match t.val with
  | none => 0
  | some a => Scored.charge w (H ∪ (univ \ a.S))

def testedScore (δ : ℝ) (t : Slot P) : Bool :=
  decide (priorScore P H w t ≤ Scored.charge w H + δ)

def intensity [∀ i, Fintype (Ω i)] (J : ∀ j, Ω j → Finset V)
    (μ : ∀ j, Ω j → ℝ) (y : V) : ℝ :=
  ∑ j, ∑ a, μ j a * (if y ∈ J j a then 1 else 0)

end CriticalCounting.ForecastSwap.LiftedPulse
