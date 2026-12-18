import CriticalCounting.Walks
import Lean

/-! Axiom audit of the formalization of *Critical Ising and hard-core counting by compressing
walks* (`paper/critical-counting-walks.pdf`, modules `CriticalCounting/Walks/`).

Part 1 prints the headline statements and their axioms.  Part 2 enumerates *all* constants
defined in every `Walks` module (theorems and definitions, including auxiliary ones), collects
the axioms each depends on, and prints one line per constant with a summary.  Any axiom other
than `propext`, `Classical.choice`, `Quot.sound` is reported as `NONSTANDARD`.
Output: `audit/axioms_walks.txt`. -/

open Lean Elab Command

namespace CriticalCounting.Walks

/-! ## Part 1: headline statements -/

-- Ising (Theorem 1.1): accuracy, simple graphs and raw multigraph/array input
#check @Ising.Final.isingSimple_correct
#print axioms Ising.Final.isingSimple_correct
#check @Ising.Final.isingAlg_correct
#print axioms Ising.Final.isingAlg_correct
#check @Ising.Final.isingArray_correct
#print axioms Ising.Final.isingArray_correct
-- Ising: accuracy and polynomial time in the TimeM cost model
#check @Cost.IsingRun.ising_fptas
#print axioms Cost.IsingRun.ising_fptas
#check @Cost.IsingRun.isingAlgM_val
#print axioms Cost.IsingRun.isingAlgM_val
-- Hard-core (Theorem 1.2): unconditional accuracy
#check @HardCore.Alg.hcAlg_correct
#print axioms HardCore.Alg.hcAlg_correct
-- Proposition 3.1 (stated, NOT proved) and the conditional results
#print HardCore.Prop31At
#print HardCore.Prop31
#check @HardCore.Alg.hcAlg_accept_polylog
#print axioms HardCore.Alg.hcAlg_accept_polylog
#check @Cost.hcAlgM_quasipoly
#print axioms Cost.hcAlgM_quasipoly
#check @Cost.hcAlgM_val
#print axioms Cost.hcAlgM_val
-- Key lemmas of the paper
#check @norm_herd_sub_le
#print axioms norm_herd_sub_le
#check @Ising.portNet_ratio_eq
#print axioms Ising.portNet_ratio_eq
#check @Ising.TurnNet.Valid.lemma_2_2
#print axioms Ising.TurnNet.Valid.lemma_2_2
#check @Ising.TurnNet.Valid.accuracy
#print axioms Ising.TurnNet.Valid.accuracy
#check @HardCore.checkBound_sub
#print axioms HardCore.checkBound_sub
#check @HardCore.Sample.sample_momentMatch
#print axioms HardCore.Sample.sample_momentMatch
#check @HardCore.trial_accepted
#print axioms HardCore.trial_accepted

end CriticalCounting.Walks

/-! ## Part 2: every declaration -/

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
  CriticalCounting.Walks.Average
  CriticalCounting.Walks.Cost.HCAlgM
  CriticalCounting.Walks.Cost.HCArith
  CriticalCounting.Walks.Cost.HCArithTop
  CriticalCounting.Walks.Cost.HCBase
  CriticalCounting.Walks.Cost.HCBrute
  CriticalCounting.Walks.Cost.HCClosed
  CriticalCounting.Walks.Cost.HCClosed2
  CriticalCounting.Walks.Cost.HCDriver
  CriticalCounting.Walks.Cost.HCHeadline
  CriticalCounting.Walks.Cost.HCHerd
  CriticalCounting.Walks.Cost.HCLevelBase
  CriticalCounting.Walks.Cost.HCLevelCheck
  CriticalCounting.Walks.Cost.HCLevelDefs
  CriticalCounting.Walks.Cost.HCLevelFit
  CriticalCounting.Walks.Cost.HCLevelObj
  CriticalCounting.Walks.Cost.HCLevelSpec
  CriticalCounting.Walks.Cost.HCMarkov
  CriticalCounting.Walks.Cost.HCPar
  CriticalCounting.Walks.Cost.HCPoly
  CriticalCounting.Walks.Cost.HCQP
  CriticalCounting.Walks.Cost.HCQPDefs
  CriticalCounting.Walks.Cost.HCRun
  CriticalCounting.Walks.Cost.HCSample
  CriticalCounting.Walks.Cost.HCSampleDefs
  CriticalCounting.Walks.Cost.HCSampleTime
  CriticalCounting.Walks.Cost.HCTrial
  CriticalCounting.Walks.Cost.HCTrialTime
  CriticalCounting.Walks.Cost.IsingBase
  CriticalCounting.Walks.Cost.IsingBaseAll
  CriticalCounting.Walks.Cost.IsingBaseCompress
  CriticalCounting.Walks.Cost.IsingBaseGram
  CriticalCounting.Walks.Cost.IsingBaseHerd
  CriticalCounting.Walks.Cost.IsingBaseLists
  CriticalCounting.Walks.Cost.IsingBaseListsTime
  CriticalCounting.Walks.Cost.IsingBasePorts
  CriticalCounting.Walks.Cost.IsingFinal
  CriticalCounting.Walks.Cost.IsingFinalTime
  CriticalCounting.Walks.Cost.IsingNet
  CriticalCounting.Walks.Cost.IsingParams
  CriticalCounting.Walks.Cost.IsingPoly
  CriticalCounting.Walks.Cost.IsingPolyCost
  CriticalCounting.Walks.Cost.IsingPolySizes
  CriticalCounting.Walks.Cost.IsingTable
  CriticalCounting.Walks.Cost.IsingTableTime
  CriticalCounting.Walks.HardCore.Accept
  CriticalCounting.Walks.HardCore.AcceptProduct
  CriticalCounting.Walks.HardCore.AlgGraph
  CriticalCounting.Walks.HardCore.AlgLevel
  CriticalCounting.Walks.HardCore.AlgMain
  CriticalCounting.Walks.HardCore.AlgTrial
  CriticalCounting.Walks.HardCore.Arith
  CriticalCounting.Walks.HardCore.ArithEval
  CriticalCounting.Walks.HardCore.BridgeAffine
  CriticalCounting.Walks.HardCore.BridgeChain
  CriticalCounting.Walks.HardCore.BridgeCheck
  CriticalCounting.Walks.HardCore.BridgeFeat
  CriticalCounting.Walks.HardCore.BridgeFit
  CriticalCounting.Walks.HardCore.BridgeMain
  CriticalCounting.Walks.HardCore.BridgeNormal
  CriticalCounting.Walks.HardCore.Brute
  CriticalCounting.Walks.HardCore.Check
  CriticalCounting.Walks.HardCore.CheckAux
  CriticalCounting.Walks.HardCore.CheckCounter
  CriticalCounting.Walks.HardCore.CheckPoly
  CriticalCounting.Walks.HardCore.CompleteAnalytic
  CriticalCounting.Walks.HardCore.CompleteLevel
  CriticalCounting.Walks.HardCore.CompleteMain
  CriticalCounting.Walks.HardCore.CompleteParams
  CriticalCounting.Walks.HardCore.CompleteQuery
  CriticalCounting.Walks.HardCore.CompleteRefs
  CriticalCounting.Walks.HardCore.CompleteRidge
  CriticalCounting.Walks.HardCore.CompleteStep
  CriticalCounting.Walks.HardCore.CompleteTrue
  CriticalCounting.Walks.HardCore.CompleteWitness
  CriticalCounting.Walks.HardCore.Cyl
  CriticalCounting.Walks.HardCore.Fit
  CriticalCounting.Walks.HardCore.Hist
  CriticalCounting.Walks.HardCore.Moments
  CriticalCounting.Walks.HardCore.Prop31
  CriticalCounting.Walks.HardCore.Rows
  CriticalCounting.Walks.HardCore.Sample
  CriticalCounting.Walks.HardCore.SampleAlgo
  CriticalCounting.Walks.HardCore.SampleFactor
  CriticalCounting.Walks.HardCore.SampleGram
  CriticalCounting.Walks.HardCore.SampleList
  CriticalCounting.Walks.HardCore.SampleMain
  CriticalCounting.Walks.HardCore.SampleRun
  CriticalCounting.Walks.HardCore.SampleSize
  CriticalCounting.Walks.HardCore.SampleStep
  CriticalCounting.Walks.Ising.Departures
  CriticalCounting.Walks.Ising.Departures.Basic
  CriticalCounting.Walks.Ising.Final
  CriticalCounting.Walks.Ising.FinalDefs
  CriticalCounting.Walks.Ising.FinalParams
  CriticalCounting.Walks.Ising.FinalSimple
  CriticalCounting.Walks.Ising.FinalSizes
  CriticalCounting.Walks.Ising.Gram
  CriticalCounting.Walks.Ising.Lists
  CriticalCounting.Walks.Ising.Net
  CriticalCounting.Walks.Ising.Paper
  CriticalCounting.Walks.Ising.Propagate
  CriticalCounting.Walks.Ising.PropagateAccuracy
  CriticalCounting.Walks.Ising.PropagateWalk
  CriticalCounting.Walks.Ising.RatioBound
  CriticalCounting.Walks.Ising.RatioCycles
  CriticalCounting.Walks.Ising.RatioFront
  CriticalCounting.Walks.Ising.RatioInduction
  CriticalCounting.Walks.Ising.RatioInsert
  CriticalCounting.Walks.Ising.RatioLemma
  CriticalCounting.Walks.Ising.RatioNet
  CriticalCounting.Walks.Ising.RatioPaths
  CriticalCounting.Walks.Ising.RatioPorts
  CriticalCounting.Walks.Ising.RatioQ
  CriticalCounting.Walks.Ising.Table
  CriticalCounting.Walks.Ising.TableError
  CriticalCounting.Walks.Solve
  CriticalCounting.Walks.SolveBits
  CriticalCounting.Walks.SolveCost
  CriticalCounting.Walks.SolveDet
  CriticalCounting.Walks.SolveFit
