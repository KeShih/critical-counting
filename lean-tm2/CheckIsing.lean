import CriticalCounting.Walks.Cost.IsingPoly
import CriticalCounting.Walks.Ising.Paper

/-! Print both statements and the axioms used by their proofs. -/

open CriticalCounting.Walks.Cost.IsingRun
open CriticalCounting.Walks.Ising.Paper

#check ising_fptas
#print axioms ising_fptas

#check estimate_correct
#print axioms estimate_correct
