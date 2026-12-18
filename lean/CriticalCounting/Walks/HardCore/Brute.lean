import CriticalCounting.Walks.HardCore.Arith
import CriticalCounting.HardCore.Recursion

/-!
# Walks/HardCore/Brute: the exact partition function by enumeration (termination fallback)

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §1:

> `Z_HC(G) = ∑_{I independent} λ^{|I|}`

This file is **not** part of the paper's algorithm.  The driver of `AlgMain.lean` tries the
orders `l = 1, 2, 4, …` of §3.3 only up to a fixed bound and then returns the exact partition
function computed here, so that the algorithm terminates and is correct without
Proposition 3.1.

* `bruteZ G lam`: `∑_{I ⊆ V independent} lam^{|I|}`, enumerating all subsets (computable over
  `ℚ`); `bruteZ_cast`: its cast is `hcZ G lam univ`.
* `bruteHC G d = bruteZ G (lamQ d)`, `bruteHC_cast`: `= Z_HC(G, λ_c(d))`.

## Deviations

* Fallback only (see `AlgMain.lean`); exponential time `2^n · n²`.
-/

namespace CriticalCounting.Walks.HardCore.Alg

open Finset CriticalCounting

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `∑_{I independent} lam^{|I|}` by enumeration of all vertex subsets. -/
def bruteZ (lam : ℚ) : ℚ := ∑ I ∈ (univ : Finset V).powerset.filter (IsIndep G), lam ^ I.card

theorem bruteZ_cast (lam : ℚ) : ((bruteZ G lam : ℚ) : ℝ) = hcZ G (lam : ℝ) univ := by
  simp [bruteZ, hcZ]

/-- The exact hard-core partition function at the critical activity `λ_c(d)`. -/
def bruteHC (d : ℕ) : ℚ := bruteZ G (Arith.lamQ d)

theorem bruteHC_cast (d : ℕ) : ((bruteHC G d : ℚ) : ℝ) = hcZ G (lamC d) univ := by
  rw [bruteHC, bruteZ_cast, Arith.lamQ_cast]

end CriticalCounting.Walks.HardCore.Alg
