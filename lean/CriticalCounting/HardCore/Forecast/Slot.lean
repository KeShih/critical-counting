import CriticalCounting.HardCore.Forecast.Chronology

/-!
Integration notes (review). A shared standalone definition module. It contains no theorems and makes no cost-model claim. Slot P is the subtype of Option (HState V d) whose some-values are P.Good. step t i = t.val.bind (P.child · i) is the uncut raw child map. It preserves goodness through History.child_good and is independent of any extra prior, latent coordinates and fresh draws. none is absorbing: dead nodes remain in RawRowTrial.raw with their slot weight. start s h embeds a Good root. It is intended for the RootCap glue (start P st at a restarted root) but is not yet used. The module exists so that LiftedPulse.value_eq/value_change (which need P.Good) apply at every raw node. Its only consumer is Forecast/RawPulse. Install it once. The names step/start are generic within ForecastSwap.LiftedPulse. They do not clash with PositiveStack.step only because RawPulse does not open PositiveStack.

Contributed through the Dot helper handoff resumed-forecast-20261213/hc-raw-pulse, file Slot.lean (sha256 8763cf77...); rechecked here.
-/

noncomputable section
namespace CriticalCounting.ForecastSwap.LiftedPulse

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d : ℕ} (P : PortNumbering G d)

/-- A static state is good or dead. The child map is fixed, independent
of the extra prior, latent coordinates and the fresh draw. -/
abbrev Slot := {o : Option (HState V d) // ∀ s, o = some s → P.Good s}

def step (t : Slot P) (i : Fin d) : Slot P :=
  ⟨t.val.bind (fun st => P.child st i), by
    intro a ha
    cases he : t.val with
    | none => rw [he] at ha; cases ha
    | some st => rw [he] at ha; exact P.child_good ha⟩

def start (s : HState V d) (h : P.Good s) : Slot P :=
  ⟨some s, fun _ he => by cases he; exact h⟩

end CriticalCounting.ForecastSwap.LiftedPulse
