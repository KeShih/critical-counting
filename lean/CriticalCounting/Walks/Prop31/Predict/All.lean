import CriticalCounting.Walks.Prop31.Predict.SlotMean
import CriticalCounting.Walks.Prop31.Predict.GreenPower
import CriticalCounting.Walks.Prop31.Predict.Neutral
import CriticalCounting.Walks.Prop31.Predict.Filtration
import CriticalCounting.Walks.Prop31.Predict.RawWords
import CriticalCounting.Walks.Prop31.Predict.Visits
import CriticalCounting.Walks.Prop31.Predict.Predict
import CriticalCounting.Walks.Prop31.Predict.PredictMain
import CriticalCounting.Walks.Prop31.Predict.Crossing
import CriticalCounting.Walks.Prop31.Predict.CrossingMain

/-!
# Lane L11 (walks paper §9.2, graph-free lemmas): umbrella import

* `SlotMean` — B4.2.5, the slot correction `κ = (3 − d)/4`.
* `GreenPower` — B4.2.15, `G(G^{[q]}) ⪯ G`.
* `Neutral` — B4.2.6 (eq:neutral) and the first-slot step of B4.2.7.
* `Filtration`, `RawWords` — finite filtered probability spaces, Khasminskii's bound, the raw word
  space and martingale differences.
* `Visits`, `Predict`, `PredictMain` — B4.2.9 (eq:predict).
* `Crossing`, `CrossingMain` — B4.2.10 (martingale crossings).
-/
