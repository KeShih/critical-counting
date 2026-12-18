import CriticalCounting.Walks.Prop31.WordA.Close
import CriticalCounting.Walks.Prop31.WordA.HCal
import CriticalCounting.Walks.Prop31.WordA.NodeBd
import CriticalCounting.Walks.Prop31.WordA.Nodes
import CriticalCounting.Walks.Prop31.WordA.Cost
import CriticalCounting.Walks.Prop31.WordA.Fields
import CriticalCounting.Walks.Prop31.WordA.Tanh
import CriticalCounting.Walks.Prop31.WordA.HFac
import CriticalCounting.Walks.Prop31.WordA.Cancel
import CriticalCounting.Walks.Prop31.WordA.CancelCtx
import CriticalCounting.Walks.Prop31.WordA.CancelFields
import CriticalCounting.Walks.Prop31.WordA.BpRow
import CriticalCounting.Walks.Prop31.WordA.FCx
import CriticalCounting.Walks.Prop31.WordA.CalRow
import CriticalCounting.Walks.Prop31.WordA.CalPert
import CriticalCounting.Walks.Prop31.WordA.RowGlue

/-!
# Walks Prop 3.1, lane L16 (WordA): umbrella

§9 analytic row facts on the concrete system: B4.0.1 (node closeness from `Trial`), B4.2.1 (`M ≲ 1`,
`‖Z_σ‖ ≲ 1`), B4.2.5 (`‖d̃u‖ ≲ M`), B4.2.4 ((eq:cancel), `b' ⪯ M`), B4.1.6 ((eq:pert) and `RowHyp`
of the calibrated rows). See `STATUS.md`.
-/
