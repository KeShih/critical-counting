import CriticalCounting
import Lean

/-! Axiom audit of every declaration in the wave-3 modules: Ising stability limit and coefficient
device (`Ising/Stability/`, `Ising/Device/`), hard-core end-to-end wiring and Gram construction
(`HardCore/Wiring/`, `HardCore/Gram/`), general-arity tapes (`Integration/TapesGeneral/`).

The command enumerates *all* constants defined in the listed modules (theorems and
definitions, including auxiliary ones), collects the axioms each depends on, and prints
one line per constant together with a summary. Any axiom other than `propext`,
`Classical.choice`, `Quot.sound` is reported as `NONSTANDARD`. -/

open Lean Elab Command

elab "#audit_modules " mods:ident* : command => do
  let env ← getEnv
  let std : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut total := 0
  let mut thms := 0
  let mut bad := 0
  for m in mods do
    let modName := m.getId
    let some idx := env.getModuleIdx? modName
      | throwError "module {modName} not imported"
    let names := env.header.moduleData[idx.toNat]!.constNames
    for n in names do
      let some ci := env.find? n | continue
      total := total + 1
      if ci matches .thmInfo _ then thms := thms + 1
      let axs ← collectAxioms n
      let nonstd := axs.filter (fun a => !std.contains a)
      if nonstd.isEmpty then
        logInfo m!"OK {n} {axs.toList}"
      else
        bad := bad + 1
        logInfo m!"NONSTANDARD {n} {axs.toList}"
  logInfo m!"SUMMARY constants={total} theorems={thms} nonstandard={bad}"

#audit_modules
  CriticalCounting.Ising.Stability.Lists
  CriticalCounting.Ising.Stability.Limit
  CriticalCounting.Ising.Stability.Orient
  CriticalCounting.Ising.Stability.Trees
  CriticalCounting.Ising.Stability.Chain
  CriticalCounting.HardCore.Gram.CondExp
  CriticalCounting.HardCore.Gram.Empirical
  CriticalCounting.HardCore.Gram.Piece
  CriticalCounting.HardCore.Gram.SeedFactor
  CriticalCounting.HardCore.Gram.SeedInstance
  CriticalCounting.HardCore.Wiring.SpecProjection
  CriticalCounting.HardCore.Wiring.Readouts
  CriticalCounting.HardCore.Wiring.Steps
  CriticalCounting.HardCore.Wiring.Budget
  CriticalCounting.HardCore.Wiring.Estimator
  CriticalCounting.HardCore.Wiring.Main
  CriticalCounting.Ising.Device.Candidates
  CriticalCounting.Ising.Device.Retained
  CriticalCounting.Ising.Device.Assembly
  CriticalCounting.Ising.Device.Propagation
  CriticalCounting.Integration.TapesGeneral.Components
  CriticalCounting.Integration.TapesGeneral.HybridForest
  CriticalCounting.Integration.TapesGeneral.GramReduce
  CriticalCounting.Integration.TapesGeneral.Induction
  CriticalCounting.Integration.TapesGeneral.ComponentsMarkov
  CriticalCounting.Integration.TapesGeneral.JointLaw
  CriticalCounting.Integration.TapesGeneral.TwoObjective
  CriticalCounting.Integration.TapesGeneral.TwoObjectiveArity
  CriticalCounting.HardCore.Walk.Basic
  CriticalCounting.HardCore.Walk.Darts
  CriticalCounting.HardCore.Walk.Spectral
  CriticalCounting.HardCore.Walk.L2
  CriticalCounting.HardCore.Walk.Bubble
  CriticalCounting.HardCore.Walk.Heat
  CriticalCounting.HardCore.Walk.Bootstrap
  CriticalCounting.HardCore.Walk.Bridge
  CriticalCounting.HardCore.Walk.Completion
  CriticalCounting.HardCore.Walk.Entropy
  CriticalCounting.HardCore.Walk.Ports
  CriticalCounting.HardCore.Forecast.ForecastBridge
  CriticalCounting.HardCore.Walk.ScoreExp
  CriticalCounting.HardCore.Walk.GreenCut
  CriticalCounting.HardCore.Forecast.DyadicReindex
  CriticalCounting.HardCore.Walk.PairSplit
  CriticalCounting.HardCore.Walk.PreSlot
  CriticalCounting.HardCore.Forecast.AlignedDecoder
  CriticalCounting.HardCore.Forecast.ScreenedCells
  CriticalCounting.HardCore.Forecast.Chronology
  CriticalCounting.HardCore.Forecast.VirtualField
  CriticalCounting.HardCore.Forecast.BranchMixed
  CriticalCounting.HardCore.Walk.HeatProof.Scalar
  CriticalCounting.HardCore.Walk.HeatProof.Lift
  CriticalCounting.HardCore.Walk.HeatProof.Eigen
  CriticalCounting.HardCore.Walk.HeatProof.Main
  CriticalCounting.HardCore.Walk.Visits.Kraft
  CriticalCounting.HardCore.Walk.Visits.Good
  CriticalCounting.HardCore.Walk.Visits.Letters
  CriticalCounting.HardCore.Walk.Visits.Trial
  CriticalCounting.HardCore.Walk.Visits.Collision
  CriticalCounting.HardCore.Walk.Visits.Window
  CriticalCounting.HardCore.Walk.Visits.Tail
  CriticalCounting.HardCore.Walk.Visits.G1
  CriticalCounting.HardCore.Geometry.Paths
  CriticalCounting.HardCore.Geometry.Meet
  CriticalCounting.HardCore.Geometry.G3
  CriticalCounting.HardCore.Geometry.Score
  CriticalCounting.HardCore.Geometry.Defs
  CriticalCounting.HardCore.Geometry.Statements
  CriticalCounting.HardCore.Geometry.G2Det
  CriticalCounting.HardCore.Geometry.G5Viol
  CriticalCounting.HardCore.Geometry.G5
  CriticalCounting.HardCore.Walk.CycleCode
  CriticalCounting.HardCore.Walk.ScoreMoment
  CriticalCounting.HardCore.Walk.ScoreStopped
  CriticalCounting.HardCore.Walk.ScoreExpectation
  CriticalCounting.HardCore.Walk.SpineScore
  CriticalCounting.HardCore.Walk.BareScoreClaims
  CriticalCounting.HardCore.Walk.TabooLag
  CriticalCounting.HardCore.Walk.G4Lag
  CriticalCounting.HardCore.Walk.StoppedRaw
  CriticalCounting.HardCore.Walk.StoppedG4
  CriticalCounting.HardCore.Walk.G2Profile
  CriticalCounting.HardCore.Walk.AppendixC
  CriticalCounting.HardCore.Geometry.StoppedG5
  CriticalCounting.HardCore.Forecast.PositiveStack
  CriticalCounting.HardCore.Forecast.ContourFamily
  CriticalCounting.HardCore.Geometry.WindowScale
  CriticalCounting.HardCore.Geometry.G5Capture
  CriticalCounting.HardCore.Forecast.PhysicalRoots
  CriticalCounting.HardCore.Forecast.RawSpike
  CriticalCounting.HardCore.Forecast.ScoredRoots
  CriticalCounting.HardCore.Forecast.LiftedPulse
  CriticalCounting.HardCore.Geometry.CaptureSchedule
  CriticalCounting.HardCore.Forecast.Slot
  CriticalCounting.HardCore.Forecast.RawPulse
  CriticalCounting.HardCore.Geometry.CrossingMass
  CriticalCounting.HardCore.Forecast.SlotPath
  CriticalCounting.HardCore.Forecast.AllStart
  CriticalCounting.HardCore.Forecast.ScoreDefs
  CriticalCounting.HardCore.Forecast.RawClock
  CriticalCounting.HardCore.Forecast.SlotGeometry
  CriticalCounting.HardCore.Forecast.PhysicalCrossing
  CriticalCounting.HardCore.Forecast.StageCount
  CriticalCounting.HardCore.Forecast.PulseColumns
  CriticalCounting.HardCore.Forecast.ScopedMultiplier
  CriticalCounting.HardCore.Forecast.StageCost
  CriticalCounting.HardCore.Forecast.SlotCapacity
  CriticalCounting.HardCore.Forecast.EmissionCount
  CriticalCounting.HardCore.Forecast.StageSource
  CriticalCounting.HardCore.Forecast.NominalProfile
  CriticalCounting.HardCore.Forecast.RejectedTags
  CriticalCounting.HardCore.Forecast.SecantTuple
  CriticalCounting.HardCore.Forecast.FixedTilt
  CriticalCounting.HardCore.Seeds.EndpointGuard
  CriticalCounting.HardCore.Forecast.RawWordTilt
  CriticalCounting.HardCore.Forecast.RegularSecant
  CriticalCounting.HardCore.Forecast.PassGuard
  CriticalCounting.HardCore.Forecast.RealDefect
  CriticalCounting.HardCore.Forecast.Motion
  CriticalCounting.HardCore.Forecast.Recorder
  CriticalCounting.HardCore.Forecast.RealDrift
  CriticalCounting.HardCore.Forecast.NominalPayment
  CriticalCounting.HardCore.Forecast.PositiveSlots
  CriticalCounting.HardCore.Forecast.CrudeLog
  CriticalCounting.HardCore.Forecast.DensityGuard
  CriticalCounting.HardCore.Forecast.GateScale
  CriticalCounting.HardCore.Forecast.SlotCenter
  CriticalCounting.HardCore.Forecast.TicketSupport
  CriticalCounting.HardCore.Forecast.CellSites
  CriticalCounting.HardCore.Forecast.RowPulse
  CriticalCounting.HardCore.Forecast.TiltedAtom
  CriticalCounting.HardCore.Forecast.TiltedTrace
  CriticalCounting.HardCore.Forecast.NominalAdmission
  CriticalCounting.HardCore.Forecast.CrudeScale
  CriticalCounting.HardCore.Geometry.GuardCut
  CriticalCounting.HardCore.D2.Ledger
  CriticalCounting.HardCore.D2.Transport
  CriticalCounting.HardCore.D2.FixedTrial
  CriticalCounting.HardCore.D2.Positive
  CriticalCounting.HardCore.D2.EndBound
  CriticalCounting.HardCore.D3.LogColumn
  CriticalCounting.HardCore.D3.Summation
  CriticalCounting.HardCore.D3.SourceKernel
  CriticalCounting.HardCore.D3.RowSums
  CriticalCounting.HardCore.D3.Absorption
  CriticalCounting.HardCore.D3.MotionTape
  CriticalCounting.HardCore.D3.FixedType
  CriticalCounting.HardCore.Induction.Numerics
  CriticalCounting.HardCore.Induction.Programs
  CriticalCounting.HardCore.Induction.Stacks
  CriticalCounting.HardCore.Induction.Setup
