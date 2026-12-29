import FPTASBoth.Ising.RelativeError
import AuditCore

/-! Verify the full Ising machine with the original accuracy and step requirements. -/
open Lean
#print FPTASBoth.Ising.FPTAS
#print FPTASBoth.Ising.UltimateTarget
#check FPTASBoth.Ising.program
#check FPTASBoth.Ising.finite_machine
#check FPTASBoth.Ising.relative_error

example : FPTASBoth.Ising.UltimateTarget := FPTASBoth.Ising.machine
#print axioms FPTASBoth.Ising.program
#print axioms FPTASBoth.Ising.finite_machine
#print axioms FPTASBoth.Ising.machine
#print axioms FPTASBoth.Ising.relative_error

#eval FPTASAudit.check #[``FPTASBoth.Ising.program, ``FPTASBoth.Ising.finite_machine,
  ``FPTASBoth.Ising.machine, ``FPTASBoth.Ising.relative_error]
