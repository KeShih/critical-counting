import FPTASBoth.Ising.RelativeError
import Lean.Util.CollectAxioms

/-! Check the Ising deliverable without importing any hard-core proof.
For auxiliary declarations accept any subset of the standard three axioms. -/
open Lean
#print FPTASBoth.Ising.UltimateTarget
#print FPTASBoth.Ising.FPTAS
#check FPTASBoth.Ising.program
#check FPTASBoth.Ising.finite_machine
#check FPTASBoth.Ising.relative_error
example : FPTASBoth.Ising.UltimateTarget := FPTASBoth.Ising.machine
#print axioms FPTASBoth.Ising.program
#print axioms FPTASBoth.Ising.finite_machine
#print axioms FPTASBoth.Ising.machine
#print axioms FPTASBoth.Ising.relative_error

#eval show CoreM Unit from do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  for n in #[``FPTASBoth.Ising.program, ``FPTASBoth.Ising.finite_machine,
      ``FPTASBoth.Ising.machine, ``FPTASBoth.Ising.relative_error] do
    let axioms ← collectAxioms n
    unless axioms == allowed do throwError "Unexpected axioms for {n} {axioms}"
  let mut total := 0
  let mut thms := 0
  let mut newThms := 0
  for (n,ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let r := env.header.moduleNames[idx.toNat]!.getRoot
    if r == `CritFPTAS then throwError "Unexpected hard-core import {n}"
    unless r == `FPTASBoth || r == `CriticalCounting do continue
    if let .axiomInfo _ := ci then throwError "New axiom {n}"
    let axioms ← collectAxioms n
    unless axioms.all (fun a => allowed.contains a) do
      throwError "Extra axioms for {n} {axioms}"
    total := total + 1
    if ci.isTheorem then
      thms := thms + 1
      if r == `FPTASBoth then newThms := newThms + 1
  unless thms > newThms && newThms > 0 do throwError "Incomplete imports"
  IO.println s!"ISING declarations={total} theorems={thms} new_theorems={newThms} unexpected=0"
