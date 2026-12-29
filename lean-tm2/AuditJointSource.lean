import CritFPTAS
import CriticalCounting
import FPTASBoth
import FPTASBoth.BitCharge
import FPTASBoth.Ising.OutputLength
import Lean.Util.CollectAxioms

/-! Verify the complete project import closures, including types and values of
definitions, private declarations and generated constants. The foundational
and machine results below must have exactly the standard three dependencies. -/
open Lean

example : CritFPTAS.MilestoneAHeadline CritFPTAS.MSA.κA CritFPTAS.MilestoneAAsm.pureFixed
    CritFPTAS.MilestoneAAsm.mirrorFixed := CritFPTAS.CA1V2J.Asm.headline
example : FPTASBoth.Ising.UltimateTarget ∧ CritFPTAS.UltimateTarget := FPTASBoth.both

#print axioms CritFPTAS.CA1V2J.P16.P16K3.kbd_done
#print axioms CritFPTAS.CA1V2J.P22.K.registers_done
#print axioms CritFPTAS.CA1V2J.Asm.headline
#print axioms FPTASBoth.Ising.program
#print axioms FPTASBoth.Ising.finite_machine
#print axioms FPTASBoth.Ising.machine
#print axioms FPTASBoth.Ising.relative_error
#print axioms FPTASBoth.HardInput.program
#print axioms FPTASBoth.HardInput.finite_machine
#print axioms FPTASBoth.HardInput.machine
#print axioms FPTASBoth.HardInput.relative_error
#print axioms FPTASBoth.both
#print axioms FPTASBoth.tagged_machine

#eval show CoreM Unit from do
  let env ← getEnv
  let allowed : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]
  let targets := #[``CritFPTAS.CA1V2J.P16.P16K3.kbd_done, ``CritFPTAS.CA1V2J.P22.K.registers_done,
    ``CritFPTAS.CA1V2J.Asm.headline,
    ``FPTASBoth.Ising.program, ``FPTASBoth.Ising.finite_machine,
    ``FPTASBoth.Ising.machine, ``FPTASBoth.Ising.relative_error,
    ``FPTASBoth.HardInput.program, ``FPTASBoth.HardInput.finite_machine,
    ``FPTASBoth.HardInput.machine, ``FPTASBoth.HardInput.relative_error,
    ``FPTASBoth.both, ``FPTASBoth.tagged_machine]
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
  IO.println s!"JOINT declarations={total} theorems={hc+cc+shared} full={full} unexpected=0"
  IO.println s!"ROOTS CritFPTAS={hc} CriticalCounting={cc} FPTASBoth={shared} targets={targets.size}"
