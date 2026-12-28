import CritFPTAS.SCClockAPI

/-!
# snclock node `recordProb_mul_ex` (SCPROB-BRIDGE, review item 6)

Node file of the snclock v1 parallel plan (`reports/SCCLOCK-design.md` §10; node-file convention
§10.2): namespace `CritFPTAS.SCClock.N`, main theorem `recordProb_mul_ex` with the binders and
conclusion of the frozen statement `CritFPTAS.SCClock.ClockData.recordProb_mul_ex`
(`SCClockNodes.lean:315`) copied verbatim, plus the single `may_assume` hypothesis
`H_sum_recs_succ_append` (the frozen statement `ClockData.sum_recs_succ_append` with `V`, `M` fixed,
all other binders quantified), appended before the colon as in `scratch/snclock/PlanSigs.lean`.
`recordProb_mul_ex_proof` is the same theorem under the name requested by the prover task.

Statement: for every history `w` (oldest letter first) and test function `F` of records,
`P(recOf w) · E_κ[F(record after n more steps) | w] = ∑_{r ∈ recs n} P(r ++ recOf w) F(r ++ recOf w)`.

Source: review item 6, "sum_{r in recs k} recordProb r * F r = ex kappa k [] F-tilde";
`G1-clocks.md` §6 item 3 (the filtration `F_k` of the record).

Proof. Induction on `n`, generalizing `w`.
* `n = 0`: `ex κ 0 w G = G w` and `recs 0 = {[]}`, `[] ++ r = r`.
* `n + 1`: `ex κ (n+1) w G = ∑_a κ w a · ex κ n (w ++ [a]) G` (definitional). The key identity
  (`recordProb_mul_ex_step`) is `P(recOf w) · κ w a = P(a :: recOf w) = P(recOf (w ++ [a]))` for
  **every** history `w`: by `recordProb_cons` the right side is `P(recOf w) · transProb (A_w) |w| a`;
  if `P(recOf w) ≠ 0` then `A_w = annSet (recOf w)` is independent (`annSet_valid`) and `κ w a` is
  that `transProb` (`length_recOf`); if `P(recOf w) = 0` both sides vanish. Then `mul_sum`, the
  induction hypothesis at `w ++ [a]`, `recOf_append_singleton`, `sum_alph`; on the right
  `H_sum_recs_succ_append` at `r ↦ P(r ++ recOf w) F(r ++ recOf w)` and
  `(r ++ [N]) ++ recOf w = r ++ N :: recOf w` (`List.append_assoc`, `List.singleton_append`).

Reuse: `CritFPTAS.SCClock.ClockData.recordProb_cons`, `annSet_valid` (`SCClock.lean`);
`recOf_append_singleton`, `length_recOf`, `sum_alph`, the definitions `recOf`, `clockKernel`
(`SCClockExtDefs.lean`); the definition `CriticalCounting.HardCore.Walk.Entropy.ex` (previous
project; its successor equation is `rfl`); Mathlib `Finset.mul_sum`, `Finset.sum_congr`,
`Finset.sum_singleton`, `List.append_assoc`, `List.singleton_append`, `List.nil_append`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCClock.N

open Finset CritFPTAS.SCClock CritFPTAS.SCClock.ClockData
open CriticalCounting.HardCore.Walk.Entropy (IsKernel ex)

section CD

variable {V : Type*} [DecidableEq V] {M : ClockData V}

/-- Helper (one kernel step is one record step): for every history `w` and letter `a`,
`P(recOf w) · κ(w, a) = P(recOf (w ++ [a]))`, including histories of probability zero (where the
kernel is patched). -/
theorem recordProb_mul_ex_step (hM : M.Valid) (w : List M.Alph) (a : M.Alph) :
    M.recordProb (M.recOf w) * M.clockKernel w a = M.recordProb (M.recOf (w ++ [a])) := by
  rw [recOf_append_singleton, recordProb_cons hM, length_recOf]
  by_cases h0 : M.recordProb (M.recOf w) = 0
  · rw [h0, zero_mul, zero_mul]
  · have hA := (annSet_valid hM h0).1
    unfold clockKernel
    rw [if_pos hA]

/-- **The record law is the kernel law, from any history.** For every history `w` (oldest first)
and every test function `F` of records:
`P(recOf w) · E_κ[F(record after n more steps) | w] = ∑_{r ∈ recs n} P(r ++ recOf w) F(r ++ recOf w)`.

Source: review item 6, "sum_{r in recs k} recordProb r * F r = ex kappa k [] F-tilde"; `G1-clocks.md`
§6 item 3 (the filtration `F_k` of the record). -/
theorem recordProb_mul_ex (hM : M.Valid) (n : ℕ) (w : List M.Alph) (F : List (Finset V) → ℝ)
    (H_sum_recs_succ_append : ∀ (k : ℕ) (F : List (Finset V) → ℝ),
      ∑ r ∈ M.recs (k + 1), F r = ∑ N ∈ M.B.powerset, ∑ r ∈ M.recs k, F (r ++ [N])) :
    M.recordProb (M.recOf w) * ex M.clockKernel n w (fun u => F (M.recOf u)) =
      ∑ r ∈ M.recs n, M.recordProb (r ++ M.recOf w) * F (r ++ M.recOf w) := by
  induction n generalizing w with
  | zero =>
    simp only [ex, ClockData.recs, sum_singleton, List.nil_append]
  | succ n ih =>
    have hex : ex M.clockKernel (n + 1) w (fun u => F (M.recOf u)) =
        ∑ a, M.clockKernel w a * ex M.clockKernel n (w ++ [a]) (fun u => F (M.recOf u)) := rfl
    rw [hex, mul_sum, H_sum_recs_succ_append n (fun r => M.recordProb (r ++ M.recOf w) *
      F (r ++ M.recOf w))]
    have hL : ∀ a : M.Alph,
        M.recordProb (M.recOf w) *
            (M.clockKernel w a * ex M.clockKernel n (w ++ [a]) (fun u => F (M.recOf u))) =
          ∑ r ∈ M.recs n, M.recordProb (r ++ a.1 :: M.recOf w) * F (r ++ a.1 :: M.recOf w) := by
      intro a
      rw [← mul_assoc, recordProb_mul_ex_step hM w a, ih (w ++ [a]), recOf_append_singleton]
    rw [sum_congr rfl fun a _ => hL a,
      sum_alph (fun N => ∑ r ∈ M.recs n, M.recordProb (r ++ N :: M.recOf w) *
        F (r ++ N :: M.recOf w))]
    refine sum_congr rfl fun N _ => sum_congr rfl fun r _ => ?_
    rw [List.append_assoc, List.singleton_append]

/-- The same theorem under the name requested by the node task (type verbatim the frozen
statement `CritFPTAS.SCClock.ClockData.recordProb_mul_ex`, with the `may_assume` hypothesis
`H_sum_recs_succ_append` appended). -/
theorem recordProb_mul_ex_proof (hM : M.Valid) (n : ℕ) (w : List M.Alph)
    (F : List (Finset V) → ℝ)
    (H_sum_recs_succ_append : ∀ (k : ℕ) (F : List (Finset V) → ℝ),
      ∑ r ∈ M.recs (k + 1), F r = ∑ N ∈ M.B.powerset, ∑ r ∈ M.recs k, F (r ++ [N])) :
    M.recordProb (M.recOf w) * ex M.clockKernel n w (fun u => F (M.recOf u)) =
      ∑ r ∈ M.recs n, M.recordProb (r ++ M.recOf w) * F (r ++ M.recOf w) :=
  recordProb_mul_ex hM n w F (H_sum_recs_succ_append := H_sum_recs_succ_append)

end CD

end CritFPTAS.SCClock.N

#print axioms CritFPTAS.SCClock.N.recordProb_mul_ex_step
#print axioms CritFPTAS.SCClock.N.recordProb_mul_ex
#print axioms CritFPTAS.SCClock.N.recordProb_mul_ex_proof
