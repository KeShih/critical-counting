import CriticalCounting.Walks.Prop31.Away.Kraft
import CriticalCounting.Walks.Prop31.Away.ProbePath
import CriticalCounting.Walks.Prop31.Away.Probe
import CriticalCounting.Walks.Prop31.Away.ProbeSum
import CriticalCounting.Walks.Prop31.Away.ProbeGreen
import CriticalCounting.Walks.Prop31.Away.ProbeBound
import CriticalCounting.Walks.Prop31.Away.PiBound
import CriticalCounting.Walks.Prop31.Away.TwoHaz
import CriticalCounting.Walks.Prop31.Away.Jextra
import CriticalCounting.Walks.Prop31.Away.Terms
import CriticalCounting.Walks.Prop31.Away.Vary
import CriticalCounting.Walks.Prop31.Away.Split
import CriticalCounting.Walks.Prop31.Away.Return
import CriticalCounting.Walks.Prop31.Away.RetTerm
import CriticalCounting.Walks.Prop31.Away.Bridge
import CriticalCounting.Walks.Prop31.Away.Third

/-!
# Lane L14 (Away): paper §9.3, rows away from the fixed point — umbrella module

See `STATUS.md`. Probes and markers (B4.3.2), the Π-bound and `I_s` (B4.3.3), (eq:Jextra) (B4.3.1),
the first three terms (B4.3.4), (eq:twohazards) (B4.3.5), the return terms (B4.3.6), the bridge
to L13's continuation expectation, and the third term of (eq:remaining).
-/
