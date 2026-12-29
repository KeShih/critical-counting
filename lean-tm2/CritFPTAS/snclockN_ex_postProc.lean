import CritFPTAS.SCClockAPI

/-!
# snclock node `ex_postProc` (SCPROB-BRIDGE, review item 6)

Node file of the snclock v1 parallel plan (`reports/SCCLOCK-design.md` §10; node-file convention
§10.2): namespace `CritFPTAS.SCClock.N`, main theorem `ex_postProc` with the binders and conclusion
of the frozen statement `CritFPTAS.SCClock.ClockData.ex_postProc` (`SCClockNodes.lean:333`) copied
verbatim; no `may_assume` entries, hence no `H_` hypotheses. `ex_postProc_proof` is the same theorem
under the name requested by the prover task.

Statement: for every history `w` and test function `f`, `ex κ n w (postProc f) = postProc f w`, i.e.
the posterior-expectation process `E[f(σ) | F_k]` is a martingale of the SCPROB kernel model
(`IsKernel`/`ex`) driven by the clock kernel `κ = M.clockKernel`.

Source: `G1-clocks.md` §6 item 3, "`m_k = E[σ|F_k]` is a martingale"; `observations.md` §3, "For a
fixed `h` the conditional exponential moment in `L_t(h)` is a martingale"; review item 6.

Proof. Induction on `n`, generalizing `w`; `ex κ (n+1) w F = ∑ a, κ w a · ex κ n (w ++ [a]) F` holds
by definition, so after the induction hypothesis only the one-step identity
`∑ a, κ w a · postProc f (w ++ [a]) = postProc f w` (`ex_postProc_step`) remains. With
`A = annSet (recOf w)` and `k = |w|`, `postProc f (w ++ [a]) = postE (A ∪ a) (k+1) f`
(`recOf_append_singleton`, `annSet` of a cons, `List.length_append`).
* `A` independent in `G[S]`: `κ w a = transProb A k a`, and the sum over the alphabet is the sum over
  `B.powerset` (`sum_alph`), which is `postE A k f` by MIX (`postE_mix hM hA`).
* otherwise: `κ w ·` is the indicator of `∅` (`sum_ite_eq'`, `empty_mem_powerset`), so the sum is
  `postE (A ∪ ∅) (k+1) f = postE A (k+1) f` (`union_empty`), and both `postE A (k+1) f` and
  `postE A k f` vanish (`ex_postProc_postE_of_not_mem`): `postLaw A _ I ≠ 0` needs `A ⊆ I` with `I`
  independent in `G[S]`, which forces `A` independent in `G[S]` (`mem_indepSets`, `isIndep_mono`).

Reuse: `CritFPTAS.SCClock.ClockData.postE_mix` (MIX, `SCClock.lean`), `sum_alph`,
`recOf_append_singleton` (`SCClockExtDefs.lean`), `isIndep_mono` (`SCClock.lean`),
`CritFPTAS.SCClock.mem_indepSets` (`SCClockHC.lean`), the definitions `clockKernel`, `postProc`,
`postE`, `postLaw`, `annSet` and the previous project's `ex`
(`CriticalCounting.HardCore.Walk.Entropy`); Mathlib `Finset.sum_ite_eq'`, `Finset.sum_eq_zero`,
`Finset.empty_mem_powerset`, `Finset.union_empty`. The induction is the pattern of
`CritFPTAS.SCProb.ex_eq_of_mart` (`SCProbKernel.lean`), which is not imported (plan: "Do not import
`SCProbKernel`").
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCClock.N

open Finset CritFPTAS.SCClock CritFPTAS.SCClock.ClockData
open CriticalCounting.HardCore.Walk.Entropy (IsKernel ex)

section CD

variable {V : Type*} [DecidableEq V] {M : ClockData V}

/-- Posterior expectations at a non-independent announced set vanish: the posterior law
`postLaw A k` is zero on every independent `I` (it needs `A ⊆ I`, which would make `A` independent). -/
theorem ex_postProc_postE_of_not_mem {A : Finset V} (hA : A ∉ indepSets M.G M.S) (k : ℕ)
    (f : Finset V → ℝ) : M.postE A k f = 0 := by
  unfold postE
  refine sum_eq_zero fun I _ => ?_
  unfold postLaw
  rw [if_neg, zero_mul]
  rintro ⟨hAI, hI⟩
  apply hA
  rw [mem_indepSets] at hI ⊢
  exact ⟨hAI.trans hI.1, isIndep_mono hAI hI.2⟩

/-- **The one-step martingale identity** of the posterior-expectation process under the clock
kernel: `∑ a, κ w a · postProc f (w ++ [a]) = postProc f w`. -/
theorem ex_postProc_step (hM : M.Valid) (w : List M.Alph) (f : Finset V → ℝ) :
    ∑ a : M.Alph, M.clockKernel w a * M.postProc f (w ++ [a]) = M.postProc f w := by
  have hpp : ∀ a : M.Alph, M.postProc f (w ++ [a]) =
      M.postE (annSet (M.recOf w) ∪ a.1) (w.length + 1) f := by
    intro a
    simp only [postProc, recOf_append_singleton, annSet, List.length_append,
      List.length_singleton]
  simp_rw [hpp]
  unfold clockKernel postProc
  by_cases hA : annSet (M.recOf w) ∈ indepSets M.G M.S
  · simp only [if_pos hA]
    rw [sum_alph (fun N => M.transProb (annSet (M.recOf w)) w.length N *
      M.postE (annSet (M.recOf w) ∪ N) (w.length + 1) f)]
    exact (postE_mix hM hA w.length f).symm
  · simp only [if_neg hA]
    rw [sum_alph (fun N => (if N = ∅ then (1 : ℝ) else 0) *
      M.postE (annSet (M.recOf w) ∪ N) (w.length + 1) f)]
    simp only [ite_mul, one_mul, zero_mul]
    rw [sum_ite_eq' M.B.powerset ∅, if_pos (empty_mem_powerset _), union_empty,
      ex_postProc_postE_of_not_mem hA, ex_postProc_postE_of_not_mem hA]

/-- **Posterior expectations are kernel martingales.** For every history `w` and test function `f`:
`ex κ n w (postProc f) = postProc f w`, i.e. `E[f(σ) | F_k]` is a martingale of the kernel model.

Source: `G1-clocks.md` §6 item 3, "`m_k = E[σ|F_k]` is a martingale"; `observations.md` §3, "For a
fixed `h` the conditional exponential moment in `L_t(h)` is a martingale"; review item 6. -/
theorem ex_postProc (hM : M.Valid) (n : ℕ) (w : List M.Alph) (f : Finset V → ℝ) :
    ex M.clockKernel n w (M.postProc f) = M.postProc f w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    show ∑ a, M.clockKernel w a * ex M.clockKernel n (w ++ [a]) (M.postProc f) = _
    simp only [ih]
    exact ex_postProc_step hM w f

/-- The same theorem under the name requested by the node task (type verbatim the frozen
statement `CritFPTAS.SCClock.ClockData.ex_postProc`). -/
theorem ex_postProc_proof (hM : M.Valid) (n : ℕ) (w : List M.Alph) (f : Finset V → ℝ) :
    ex M.clockKernel n w (M.postProc f) = M.postProc f w :=
  ex_postProc hM n w f

end CD

end CritFPTAS.SCClock.N
