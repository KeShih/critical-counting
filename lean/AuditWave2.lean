import CriticalCounting
import Lean

/-! Axiom audit of every declaration in the wave-2 modules (Ising tail (2), walk norm (3),
hard-core product/clipping estimates, seed records, and the modules contributed through the Dot
helper branch and rechecked here: seed-reset bridge, seed root error, guarded merge, residual-graph
algorithm, loss propagation (4), tape bridge).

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
  CriticalCounting.HardCore.Product.Basic
  CriticalCounting.HardCore.Product.Estimate
  CriticalCounting.HardCore.Product.Composite
  CriticalCounting.HardCore.Product.Consistency
  CriticalCounting.HardCore.Product.Scaling
  CriticalCounting.HardCore.Seeds.Kernel
  CriticalCounting.HardCore.Seeds.Quantile
  CriticalCounting.HardCore.Seeds.Product
  CriticalCounting.HardCore.Seeds.Dyadic
  CriticalCounting.HardCore.Seeds.Nominal
  CriticalCounting.HardCore.Seeds.Forecast
  CriticalCounting.HardCore.Seeds.Consistency
  CriticalCounting.HardCore.Seeds.Records
  CriticalCounting.HardCore.Seeds.Reset
  CriticalCounting.HardCore.Seeds.Root
  CriticalCounting.HardCore.Seeds.Projection
  CriticalCounting.HardCore.Product.Normalize
  CriticalCounting.HardCore.Residual
  CriticalCounting.HardCore.Forecast.Triangular
  CriticalCounting.HardCore.Forecast.TriangularStack
  CriticalCounting.HardCore.Forecast.AngularLoss
  CriticalCounting.HardCore.Forecast.NeutralDecay
  CriticalCounting.HardCore.Forecast.WarmMoment
  CriticalCounting.HardCore.Forecast.CalibratedLoss
  CriticalCounting.HardCore.Forecast.CalibratedChord
  CriticalCounting.HardCore.Forecast.MaskedNeutral
  CriticalCounting.HardCore.Forecast.DiagonalLoss
  CriticalCounting.HardCore.Forecast.TriangularReadout
  CriticalCounting.HardCore.Forecast.RawRowTrial
  CriticalCounting.HardCore.Forecast.PrefixDensityBellman
  CriticalCounting.HardCore.Forecast.PrefixDensityTelescope
  CriticalCounting.HardCore.Forecast.PrefixReversal
  CriticalCounting.HardCore.Forecast.LayerEnergy
  CriticalCounting.HardCore.Forecast.UnaryPass
  CriticalCounting.HardCore.Forecast.SignedSwap
  CriticalCounting.HardCore.Forecast.ReadoutBudget
  CriticalCounting.Integration.GreedyInt
  CriticalCounting.Ising.Tail.Stack
  CriticalCounting.Ising.Tail.Orient
  CriticalCounting.Ising.Tail.Encode
  CriticalCounting.Ising.Tail.Prefix
  CriticalCounting.Ising.Tail.Decode
  CriticalCounting.Ising.Tail.Main
  CriticalCounting.Ising.WalkNorm.Epoch
  CriticalCounting.Ising.WalkNorm.Proposal
  CriticalCounting.Ising.WalkNorm.FirstReturn
  CriticalCounting.Ising.WalkNorm.Charges
  CriticalCounting.Ising.WalkNorm.SlideBack
  CriticalCounting.Ising.WalkNorm.Main
  CriticalCounting.Ising.WalkNorm.Coupling
  CriticalCounting.Ising.WalkNorm.Raw
  CriticalCounting.Ising.WalkNorm.CaseC
  CriticalCounting.Ising.WalkNorm.Loss
  CriticalCounting.Ising.TapeBridge
  CriticalCounting.Ising.AncestorMask
  CriticalCounting.Ising.PlaneShapes
  CriticalCounting.Ising.SpineGram
  CriticalCounting.Ising.SpineKernel
  CriticalCounting.Ising.SpineScalar
  CriticalCounting.Ising.SpineWindow
  CriticalCounting.Ising.PortEvents
  CriticalCounting.Ising.PortEvents.Raw
  CriticalCounting.Ising.PortEvents.FiniteTape
  CriticalCounting.Ising.PortEvents.Denominators
  CriticalCounting.Ising.PortEvents.FromWord
  CriticalCounting.Ising.PortEvents.ToWord
  CriticalCounting.Ising.PortEvents.PolymerSums
  CriticalCounting.Ising.SpineRetain
  CriticalCounting.Ising.SpineBatch
  CriticalCounting.Ising.SpinePool
  CriticalCounting.Ising.SpineCap
  CriticalCounting.Ising.SpineLayer
  CriticalCounting.Ising.SpineStation
  CriticalCounting.Ising.SpineSignedRow
  CriticalCounting.Ising.SpineMoves
  CriticalCounting.Integration.Tapes.CompactSupport
  CriticalCounting.Integration.Tapes.GramBounds
  CriticalCounting.Integration.Tapes.IntegerGreedy
  CriticalCounting.Integration.Tapes.CachedMessages
  CriticalCounting.Integration.Tapes.ScaledInput
  CriticalCounting.Integration.Tapes.Provider
  CriticalCounting.Integration.Tapes.Materialized
  CriticalCounting.Ising.Proposal.Batch
  CriticalCounting.Ising.WalkNorm.RetainedBudget
  CriticalCounting.Ising.SpineAnalytic
  CriticalCounting.Ising.SpineJoint
  CriticalCounting.Ising.SpinePathMarks
  CriticalCounting.Ising.SpinePhysical
  CriticalCounting.Ising.PortEvents.IntegerTape
  CriticalCounting.Ising.PortEvents.IntegerFirst
  CriticalCounting.Ising.PortEvents.RationalPort
  CriticalCounting.Integration.Tapes.IntegerRoot
  CriticalCounting.Ising.SpineBuilder
  CriticalCounting.Ising.SpinePhysicalSigned
  CriticalCounting.Ising.PortEvents.GraphFirst
  CriticalCounting.Ising.SpineBundle
  CriticalCounting.Ising.SpineEmit
  CriticalCounting.Ising.SpineMicro
  CriticalCounting.Ising.SpineAssemble
  CriticalCounting.Ising.SpineMicroLaw
  CriticalCounting.Ising.SpineMicroActive
  CriticalCounting.Ising.SpineMicroFibre
  CriticalCounting.Ising.SpineMicroGates
  CriticalCounting.Ising.SpineWitness
  CriticalCounting.Ising.SpineSiblings
  CriticalCounting.Ising.SpinePacketQ
  CriticalCounting.Ising.SpineRational
  CriticalCounting.Ising.SpineMicroQ
  CriticalCounting.Ising.SpinePostorder
  CriticalCounting.Ising.SpinePacketAccepted
  CriticalCounting.Ising.SpineRealization
  CriticalCounting.Ising.SpineInner
  CriticalCounting.Ising.SpinePacketWitness
  CriticalCounting.Integration.Tapes.FirstOrder
  CriticalCounting.Ising.SpinePacketBounds
  CriticalCounting.Ising.SpineStack
  CriticalCounting.Ising.SpinePacketSwap
  CriticalCounting.Ising.SpineBinaryGram
  CriticalCounting.Ising.SpinePhysicalDen
  CriticalCounting.Ising.SpineScales
  CriticalCounting.Ising.SpineRowOracle
  CriticalCounting.Ising.SpineStored
  CriticalCounting.Ising.SpineCertified
  CriticalCounting.Ising.SpineActiveLabels
  CriticalCounting.Ising.SpineTransfer
  CriticalCounting.Ising.SpineTransferIntegral
  CriticalCounting.Ising.SpinePathPay
  CriticalCounting.Ising.SpineInstall
  CriticalCounting.Ising.SpineRoute
  CriticalCounting.Ising.SpineRootID
  CriticalCounting.Ising.SpinePositiveBatch
  CriticalCounting.Ising.SpineMix
  CriticalCounting.Ising.SpinePacketTable
  CriticalCounting.Ising.SpineMaterialize
  CriticalCounting.Ising.SpineTransferOutput
  CriticalCounting.Ising.SpinePlan
  CriticalCounting.Ising.SpineSchedule
  CriticalCounting.Ising.PortEvents.PooledBits
  CriticalCounting.Ising.SpinePathPool
  CriticalCounting.Ising.SpinePathStore
  CriticalCounting.Ising.SpineCascade
  CriticalCounting.Ising.SpineDyadic
  CriticalCounting.Ising.SpineMassCache
  CriticalCounting.Ising.SpinePacketGram
  CriticalCounting.Ising.SpineProgram
  CriticalCounting.Ising.SpineStrictColumn
  CriticalCounting.Ising.SpineInstalled
  CriticalCounting.Ising.SpinePoolMachine
  CriticalCounting.Ising.SpinePathOutput
  CriticalCounting.Ising.SpineGraphColumn
  CriticalCounting.Ising.SpineSolver
  CriticalCounting.Ising.SpinePacketPaths
  CriticalCounting.Ising.SpineBudget
  CriticalCounting.Ising.SpineOuter
  CriticalCounting.Ising.SpinePresentation
  CriticalCounting.Ising.SpineRunBits
  CriticalCounting.Ising.SpineEmitter
  CriticalCounting.Ising.SpineSettings
  CriticalCounting.Ising.SpineEvaluation
  CriticalCounting.Ising.SpineEndpoint
  CriticalCounting.Ising.SpineLayerOutput
  CriticalCounting.Ising.SpineOracleOutput
  CriticalCounting.Ising.SpineCount
  CriticalCounting.Ising.SpineArrays
  CriticalCounting.Ising.SpineFinite
  CriticalCounting.Ising.SpineCountBits
  CriticalCounting.Ising.SpineRouteBill
  CriticalCounting.Ising.Cost.TimeM
  CriticalCounting.Ising.Cost.Params
  CriticalCounting.Ising.Cost.RunQ
  CriticalCounting.Ising.Cost.Guards
  CriticalCounting.Ising.Cost.Outer
