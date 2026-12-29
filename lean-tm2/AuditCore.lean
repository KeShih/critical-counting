import FPTASBoth.HardPrecision
import FPTASBoth.Poly
import FPTASBoth.NatBits
import FPTASBoth.Greedy
import FPTASBoth.LA.Basic
import FPTASBoth.Ising.AvoidSize
import FPTASBoth.BitCharge
import FPTASBoth.ExternalLength
import FPTASBoth.Ising.Insert
import FPTASBoth.Loop
import FPTASBoth.Chunks
import FPTASBoth.HardGraph
import FPTASBoth.Ising.Coverage
import FPTASBoth.Ising.OutputLength
import FPTASBoth.IndexRealize
import FPTASBoth.Traverse
import FPTASBoth.Amounts
import Lean.Util.CollectAxioms

/-! Check the first shared results without importing unverified implementation files. -/
open Lean

def FPTASAudit.check (headline : Array Name) : CoreM Unit := do
  let env ← getEnv
  let allowed : Array Name := #[``propext,``Classical.choice,``Quot.sound]
  for n in headline do
    let a ← collectAxioms n
    unless a == allowed do throwError "Unexpected axioms for {n}: {a}"
  let mut seen := 0
  let mut full := 0
  let mut legacy := 0
  for (n,ci) in env.constants.toList do
    let some idx := env.getModuleIdxFor? n | continue
    let r := env.header.moduleNames[idx.toNat]!.getRoot
    unless r == `FPTASBoth || r == `CritFPTAS || r == `CriticalCounting do continue
    if let .axiomInfo _ := ci then throwError "New axiom {n}"
    unless ci.isTheorem do continue
    let a ← collectAxioms n
    unless a.all (fun k => allowed.contains k) do throwError "Extra axioms for {n}: {a}"
    if r == `FPTASBoth then
      seen := seen + 1
      if a.size == 3 then full := full + 1
    else
      legacy := legacy + 1
  unless seen > 0 && legacy > 0 do throwError "Incomplete imports"
  IO.println s!"AUDIT new={seen} full={full} legacy={legacy} unexpected=0"

#print axioms FPTASBoth.precision_bounds
#print axioms FPTASBoth.HardInput.graph_guarantee
#print axioms FPTASBoth.binary_digits
#print axioms FPTASBoth.Wire.transfer
#print axioms FPTASBoth.Wire.transfer_finite
#print axioms FPTASBoth.Greedy.solve_eq
#print axioms FPTASBoth.LA.mul_eq
#print axioms FPTASBoth.Ising.Avoid.mass_cost_eq

#print axioms FPTASBoth.BitLength.rational
#print axioms FPTASBoth.BitLength.packed_external
#print axioms FPTASBoth.BitLength.power_budget
#print axioms FPTASBoth.Ising.Avoid.table_length_bound

#print axioms FPTASBoth.Realize.trace
#print axioms FPTASBoth.Chunks.reverse_poly
#print axioms FPTASBoth.Ising.normalized_eq

#print axioms FPTASBoth.Realize.read
#print axioms FPTASBoth.Run.traverse
#print axioms FPTASBoth.Run.table
#print axioms FPTASBoth.Ising.algorithm_correct
#print axioms FPTASBoth.Ising.algorithm_encoding_poly
#print axioms FPTASBoth.Ising.graph_length
#print axioms FPTASBoth.HardInput.parsePoly
#print axioms FPTASBoth.HardInput.good_iff
#print axioms FPTASBoth.HardInput.rowsPoly
#print axioms FPTASBoth.HardInput.goodPoly

#eval FPTASAudit.check #[
  ``FPTASBoth.Realize.read,
  ``FPTASBoth.Run.traverse,
  ``FPTASBoth.Run.table,
  ``FPTASBoth.Ising.algorithm_correct,
  ``FPTASBoth.Ising.algorithm_encoding_poly,
  ``FPTASBoth.Ising.graph_length,
  ``FPTASBoth.HardInput.parsePoly,
  ``FPTASBoth.HardInput.good_iff,
  ``FPTASBoth.HardInput.rowsPoly,
  ``FPTASBoth.HardInput.goodPoly,
  ``FPTASBoth.Realize.trace,
  ``FPTASBoth.Chunks.reverse_poly,
  ``FPTASBoth.Ising.normalized_eq,
  ``FPTASBoth.precision_bounds, ``FPTASBoth.HardInput.graph_guarantee,
  ``FPTASBoth.BitLength.rational,
  ``FPTASBoth.BitLength.packed_external,
  ``FPTASBoth.BitLength.power_budget,
  ``FPTASBoth.Ising.Avoid.table_length_bound,
  ``FPTASBoth.Wire.transfer, ``FPTASBoth.Wire.transfer_finite,
  ``FPTASBoth.Greedy.solve_eq, ``FPTASBoth.LA.mul_eq, ``FPTASBoth.Ising.Avoid.mass_cost_eq]
