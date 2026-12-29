import AuditCore
import FPTASBoth.Ising.Precision
import FPTASBoth.Ising.Params
import FPTASBoth.Ising.AvoidPoly
import FPTASBoth.GreedyBoth
import FPTASBoth.Output
import FPTASBoth.LA.Poly
import FPTASBoth.Arithmetic
import FPTASBoth.Bisection

/-! Check the shared arithmetic and reductions before checking the two full machines. -/
#print axioms FPTASBoth.Ising.accuracy
#print axioms FPTASBoth.Ising.graph_time
#print axioms FPTASBoth.Ising.algorithm_poly
#print axioms FPTASBoth.Ising.countM_poly
#print axioms FPTASBoth.Ising.countJ_poly
#print axioms FPTASBoth.Ising.Avoid.frozen_eq
#print axioms FPTASBoth.Ising.Avoid.frozenPoly
#print axioms FPTASBoth.Ising.Avoid.tablePoly
#print axioms FPTASBoth.Greedy.hard
#print axioms FPTASBoth.Greedy.ising
#print axioms FPTASBoth.Output.packed_output
#print axioms FPTASBoth.LA.mul_poly
#print axioms FPTASBoth.LA.dot_poly
#print axioms FPTASBoth.Bisection.correct
#print axioms FPTASBoth.Bisection.realize
#print axioms FPTASBoth.Arithmetic.lower
#print axioms FPTASBoth.Arithmetic.lowerRelative

#eval FPTASAudit.check #[
  ``FPTASBoth.Ising.accuracy,
  ``FPTASBoth.Ising.graph_time,
  ``FPTASBoth.Ising.algorithm_poly,
  ``FPTASBoth.Ising.countM_poly,
  ``FPTASBoth.Ising.countJ_poly,
  ``FPTASBoth.Ising.Avoid.frozen_eq,
  ``FPTASBoth.Ising.Avoid.frozenPoly,
  ``FPTASBoth.Ising.Avoid.tablePoly,
  ``FPTASBoth.Greedy.hard,
  ``FPTASBoth.Greedy.ising,
  ``FPTASBoth.Output.packed_output,
  ``FPTASBoth.LA.mul_poly,
  ``FPTASBoth.LA.dot_poly,
  ``FPTASBoth.Bisection.correct,
  ``FPTASBoth.Bisection.realize,
  ``FPTASBoth.Arithmetic.lower,
  ``FPTASBoth.Arithmetic.lowerRelative]
