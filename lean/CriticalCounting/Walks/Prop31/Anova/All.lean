import CriticalCounting.Walks.Prop31.Anova.Basic
import CriticalCounting.Walks.Prop31.Anova.Decomp
import CriticalCounting.Walks.Prop31.Anova.Order
import CriticalCounting.Walks.Prop31.Anova.Double
import CriticalCounting.Walks.Prop31.Anova.Swaps
import CriticalCounting.Walks.Prop31.Anova.Selector
import CriticalCounting.Walks.Prop31.Anova.SelectorMass
import CriticalCounting.Walks.Prop31.Anova.Cube
import CriticalCounting.Walks.Prop31.Anova.Legality
import CriticalCounting.Walks.Prop31.Anova.Bounds
import CriticalCounting.Walks.Prop31.Anova.Unions
import CriticalCounting.Walks.Prop31.Anova.Cond
import CriticalCounting.Walks.Prop31.Anova.Chords

/-!
# Lane L2: abstract finite product spaces (aggregator)

Imports every module of `CriticalCounting.Walks.Prop31.Anova`: the ANOVA decomposition
(`Decomp`), orders and tails with the product rule (`Order`), the replacement identity
(eq:swaps) (`Swaps`), the fair-bit selector coupling (`Selector`, `SelectorMass`), truncated
decision trees on fair bits (`Cube`), and exponential tails of conjunctions of unary and binary
tests (`Legality`), and the supplementary lemmas of the §4 blueprint (`Bounds`: A1(e),(h), A2, A4;
`Unions`: A5; `Cond`: A8; `Chords`: A9).  Paper: `critical-counting-walks.tex`, §4, "Replacing intervals" and
"Restoring legality".
-/
