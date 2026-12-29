import FPTASBoth
import AuditCore

/-! Inspect the joint import closure. A missing header, an extra axiom, or
a mismatch in a headline declaration should make this module fail. -/
open Lean

#check FPTASBoth.Ising.FPTAS
#print FPTASBoth.Ising.FPTAS
#print CritFPTAS.FPTAS
#check FPTASBoth.Ising.program
#check FPTASBoth.Ising.finite_machine
#check FPTASBoth.Ising.relative_error
#check FPTASBoth.HardInput.relative_error
#check FPTASBoth.HardInput.finite_machine
#check CritFPTAS.FPTAS.relative_error

example : FPTASBoth.Ising.UltimateTarget := FPTASBoth.Ising.machine
example : CritFPTAS.UltimateTarget := FPTASBoth.HardInput.machine
example : FPTASBoth.Ising.UltimateTarget ∧ CritFPTAS.UltimateTarget := FPTASBoth.both

#print axioms FPTASBoth.Ising.program
#print axioms FPTASBoth.Ising.finite_machine
#print axioms FPTASBoth.Ising.machine
#print axioms FPTASBoth.Ising.relative_error
#print axioms FPTASBoth.HardInput.finite_machine
#print axioms FPTASBoth.HardInput.relative_error
#print axioms FPTASBoth.HardInput.machine
#print axioms FPTASBoth.both
#print axioms FPTASBoth.tagged_machine

#eval FPTASAudit.check #[``FPTASBoth.Ising.program,``FPTASBoth.Ising.finite_machine,
    ``FPTASBoth.Ising.machine,``FPTASBoth.Ising.relative_error,
    ``FPTASBoth.HardInput.relative_error,
    ``FPTASBoth.HardInput.finite_machine,``FPTASBoth.HardInput.machine,``FPTASBoth.both,``FPTASBoth.tagged_machine]
