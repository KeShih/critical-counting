import FPTASBoth.HardProgram
import FPTASBoth.HardLength
import Lean.Util.CollectAxioms

/-! Check the implementation independent of selection and accuracy.
No graph or precision is available when choosing the parameters. -/
open Lean
#check FPTASBoth.HardInput.machine_of_constants
#check FPTASBoth.HardInput.fixed_output_length
#print axioms FPTASBoth.HardInput.CIT.Call.realize
#print axioms FPTASBoth.HardInput.Store.CompAlg.MixRow.covariance_realize
#print axioms FPTASBoth.HardInput.Store.CompAlg.MixRow.shrink_realize
#print axioms FPTASBoth.HardInput.Store.linear_realize
#print axioms FPTASBoth.HardInput.Store.Terms.contactRealized
#print axioms FPTASBoth.HardInput.Store.turn_of_contact_compression
#print axioms FPTASBoth.HardInput.Store.tape_bound
#print axioms FPTASBoth.HardInput.Store.estimate_of_turn
#print axioms FPTASBoth.HardInput.fixed_output_length
#print axioms FPTASBoth.HardInput.iteration
#print axioms FPTASBoth.HardInput.program
#print axioms FPTASBoth.HardInput.machine_of_constants

#eval show CoreM Unit from do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let targets := #[
    ``FPTASBoth.HardInput.CIT.Call.realize,
    ``FPTASBoth.HardInput.Store.CompAlg.MixRow.covariance_realize,
    ``FPTASBoth.HardInput.Store.CompAlg.MixRow.shrink_realize,
    ``FPTASBoth.HardInput.Store.linear_realize,
    ``FPTASBoth.HardInput.Store.Terms.contactRealized,
    ``FPTASBoth.HardInput.Store.turn_of_contact_compression,
    ``FPTASBoth.HardInput.Store.tape_bound,
    ``FPTASBoth.HardInput.Store.estimate_of_turn,
    ``FPTASBoth.HardInput.fixed_output_length,
    ``FPTASBoth.HardInput.iteration,
    ``FPTASBoth.HardInput.program,
    ``FPTASBoth.HardInput.machine_of_constants]
  for n in targets do
    let axioms ← collectAxioms n
    unless axioms == allowed do throwError "Unexpected axioms for {n} {axioms}"
  let mut total := 0
  let mut hc := 0
  let mut cc := 0
  let mut shared := 0
  let mut full := 0
  for (n, ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let r := env.header.moduleNames[idx.toNat]!.getRoot
    unless r == `FPTASBoth || r == `CritFPTAS || r == `CriticalCounting do continue
    if let .axiomInfo _ := ci then throwError "New axiom {n}"
    let axioms ← collectAxioms n
    unless axioms.all (fun a => allowed.contains a) do
      throwError "Extra axioms for {n} {axioms}"
    total := total + 1
    if ci.isTheorem then
      if r == `FPTASBoth then shared := shared + 1
      if r == `CritFPTAS then hc := hc + 1
      if r == `CriticalCounting then cc := cc + 1
      if axioms == allowed then full := full + 1
  unless shared > 0 && hc > 0 && cc > 0 do throwError "Incomplete imports"
  IO.println s!"HARD_PROGRAM declarations={total} theorems={hc+cc+shared} full={full} unexpected=0"
  IO.println s!"ROOTS CritFPTAS={hc} CriticalCounting={cc} FPTASBoth={shared} targets={targets.size}"
