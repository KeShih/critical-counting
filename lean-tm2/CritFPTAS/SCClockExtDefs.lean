import CritFPTAS.SCClockEst
import CriticalCounting.HardCore.Walk.Entropy
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# CLOCK-DISCRETE, part 5 (v1, after the statement review): definitions of the additions

Spin-core shared node CLOCK-DISCRETE (`reports/SCCLOCK-design.md` §§9–10). This file is
**sorry-free**: it holds every definition used by the v1 additions (frozen statements in
`SCClockNodes.lean`, proved additions in `SCClockAPI.lean`), together with elementary proved facts
about them. No definition here hides a source input; all are fixed computations on the finite
experiment of `SCClock.lean`.

* **(C37) block experiment** (`proof/clocks.md` §10.1): "Given the spins, use independent rate-one
  clocks at occupied sites of `B`, observing only their first announcements until a deterministic
  time `α`. Denote the joint record law by `ν` and the product of its block marginals on `B_i` by
  `π`." Here `ν = M.recordProb` (observed set `M.B`), the experiment observing only a block `B'` is
  `M.restrictB B'` (same graph, configuration law, activities and `ε`), the block marginal of a record
  is `recRestrict B' r`, `π = M.blockLaw J Bs`, its one-step kernel `M.blockKernel J Bs`, and the log
  likelihood `log(dν/dπ)` of a record is `M.logLik J Bs`. The block posterior `m̄_i` ("the posterior
  given just the observations on that block") is the posterior `(M.restrictB (Bs i)).postLaw` of the
  block experiment.
* **SCPROB bridge** (review item 6): the clock record process as a history process of the SCPROB
  kernel model `CriticalCounting.HardCore.Walk.Entropy.IsKernel`/`ex` (reused by
  `CritFPTAS.SCProb`, `SCProbKernel.lean`): alphabet `M.Alph` (newly announced sets `N ⊆ B`),
  histories oldest letter first, `M.recOf w` the record (newest first), kernel `M.clockKernel`
  (the one-step kernel `transProb`, patched to "no announcement" on histories whose announced set is
  not independent, which have probability zero), and the posterior-expectation process `M.postProc f`.
* **(C9) instance** (`proof/clocks.md` §4): `Y_k = Λ⁻¹C_kΛ⁻¹` (`C9.Ymat`), `Λ⁻¹Q_kΛ⁻¹`
  (`C9.Qmat`) and the main term `Λ⁻¹(C P⁺ C)Λ⁻¹` of `quadVar_expansion` (`C9.Pmat`), as in the
  round-0 scratch consumer check (`scratch/snclock/C9Check.lean`), now in the library.

Reuse: `CriticalCounting.HardCore.Walk.Entropy.IsKernel`, `ex` (previous project; the SCPROB kernel
model); `Finset.sum_image`, `Finset.sum_product_right`, `Finset.union_inter_distrib_right`,
`Finset.sum_coe_sort` (Mathlib); everything else from `SCClock*.lean`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCClock

open Finset

/-- The restriction of a record to the block `B'`: every newly announced set is intersected with
`B'` (the record of the same coins seen only on `B'`). -/
def recRestrict {V : Type*} [DecidableEq V] (B' : Finset V) (r : List (Finset V)) :
    List (Finset V) :=
  r.map (· ∩ B')

namespace ClockData

variable {V : Type*} [DecidableEq V] (M : ClockData V)

/-! ### (C37): the block experiments and the product of block marginals -/

/-- The same experiment observing (clocking) only the sites of `B'`: same graph, same set `S`, same
configuration law, same initial activities and same `ε`. Clocks §10.1: "In the second law only that
one block is observed." -/
def restrictB (B' : Finset V) : ClockData V := { M with B := B' }

/-- `π`, the product of the block marginals: `π(r) = ∏_{i ∈ J} P_{B_i}(r|B_i)`, where `P_{B_i}` is the
record law of the experiment observing only `B_i`. -/
noncomputable def blockLaw {ι : Type*} (J : Finset ι) (Bs : ι → Finset V) (r : List (Finset V)) :
    ℝ :=
  ∏ i ∈ J, (M.restrictB (Bs i)).recordProb (recRestrict (Bs i) r)

/-- The one-step kernel of `π`: the product of the block kernels,
`∏_{i ∈ J} P_{B_i}(N_{k+1} ∩ B_i = N ∩ B_i | A_k ∩ B_i)`. -/
noncomputable def blockKernel {ι : Type*} (J : Finset ι) (Bs : ι → Finset V) (A : Finset V)
    (k : ℕ) (N : Finset V) : ℝ :=
  ∏ i ∈ J, (M.restrictB (Bs i)).transProb (A ∩ Bs i) k (N ∩ Bs i)

/-- The log likelihood `ℓ = log(dν/dπ)` of a record: `log ν(r) − ∑_{i ∈ J} log P_{B_i}(r|B_i)`. -/
noncomputable def logLik {ι : Type*} (J : Finset ι) (Bs : ι → Finset V) (r : List (Finset V)) :
    ℝ :=
  Real.log (M.recordProb r) -
    ∑ i ∈ J, Real.log ((M.restrictB (Bs i)).recordProb (recRestrict (Bs i) r))

/-! ### The SCPROB bridge: the record process in the kernel model -/

/-- The alphabet of the clock kernel: the possible newly announced sets `N ⊆ B`. -/
abbrev Alph : Type _ := {N : Finset V // N ∈ M.B.powerset}

/-- The record (newest first) of a kernel history `w` (oldest letter first). -/
def recOf (w : List M.Alph) : List (Finset V) := (w.map Subtype.val).reverse

/-- The clock kernel: given the history `w`, the next newly announced set is `N` with probability
`transProb (A_k) k N` (`A_k` the announced set, `k = |w|`); on histories whose announced set is not
independent in `G[S]` (records of probability zero) it is patched to "no announcement", so that it
is a kernel (`IsKernel`) everywhere. -/
noncomputable def clockKernel (w : List M.Alph) (N : M.Alph) : ℝ :=
  if annSet (M.recOf w) ∈ indepSets M.G M.S then M.transProb (annSet (M.recOf w)) w.length N.1
  else if N.1 = ∅ then 1 else 0

/-- The posterior-expectation process `E[f(σ) | F_k]` along kernel histories. -/
noncomputable def postProc (f : Finset V → ℝ) (w : List M.Alph) : ℝ :=
  M.postE (annSet (M.recOf w)) w.length f

/-! ### Elementary facts (proved) -/

variable {M}

@[simp] theorem restrictB_B (B' : Finset V) : (M.restrictB B').B = B' := rfl

theorem restrictB_valid (hM : M.Valid) (B' : Finset V) : (M.restrictB B').Valid :=
  ⟨hM.a_nonneg, hM.eps_nonneg, hM.eps_le_one⟩

theorem restrictB_gibbs (B' : Finset V) : (M.restrictB B').gibbs = M.gibbs := rfl

theorem length_recRestrict (B' : Finset V) (r : List (Finset V)) :
    (recRestrict B' r).length = r.length := by
  simp [recRestrict]

theorem annSet_recRestrict (B' : Finset V) (r : List (Finset V)) :
    annSet (recRestrict B' r) = annSet r ∩ B' := by
  induction r with
  | nil => simp [recRestrict, annSet]
  | cons N r ih =>
    have e : recRestrict B' (N :: r) = (N ∩ B') :: recRestrict B' r := rfl
    rw [e]
    simp only [annSet]
    rw [ih, union_inter_distrib_right]

theorem recRestrict_mem_recs (B' : Finset V) :
    ∀ {k : ℕ} {r : List (Finset V)}, r ∈ M.recs k → recRestrict B' r ∈ (M.restrictB B').recs k
  | 0, r, h => by
    simp only [recs, mem_singleton] at h ⊢
    subst h; rfl
  | k + 1, r, h => by
    simp only [recs, mem_image, mem_product] at h ⊢
    obtain ⟨⟨N, r'⟩, ⟨_, hr'⟩, rfl⟩ := h
    exact ⟨(N ∩ B', recRestrict B' r'),
      ⟨mem_powerset.mpr inter_subset_right, recRestrict_mem_recs B' hr'⟩, rfl⟩

/-- The records of length `k + 1` are `N :: r` with `N ⊆ B` and `r` of length `k` (no probability). -/
theorem sum_recs_succ_eq {β : Type*} [AddCommMonoid β] (k : ℕ) (F : List (Finset V) → β) :
    ∑ r ∈ M.recs (k + 1), F r = ∑ r ∈ M.recs k, ∑ N ∈ M.B.powerset, F (N :: r) := by
  simp only [recs]
  rw [sum_image]
  · rw [sum_product_right]
  · intro p _ q _ h
    simp only [List.cons.injEq] at h
    exact Prod.ext h.1 h.2

/-- The empty record has probability one. -/
theorem recordProb_nil (hM : M.Valid) : M.recordProb [] = 1 := by
  unfold recordProb
  simp only [recW, mul_one]
  exact sum_gibbs hM

@[simp] theorem recOf_nil : M.recOf [] = [] := rfl

@[simp] theorem recOf_append_singleton (w : List M.Alph) (a : M.Alph) :
    M.recOf (w ++ [a]) = a.1 :: M.recOf w := by
  simp [recOf]

theorem recOf_cons (a : M.Alph) (w : List M.Alph) : M.recOf (a :: w) = M.recOf w ++ [a.1] := by
  simp [recOf]

@[simp] theorem length_recOf (w : List M.Alph) : (M.recOf w).length = w.length := by
  simp [recOf]

/-- Sums over the alphabet are sums over `B.powerset`. -/
theorem sum_alph {β : Type*} [AddCommMonoid β] (g : Finset V → β) :
    ∑ a : M.Alph, g a.1 = ∑ N ∈ M.B.powerset, g N :=
  Finset.sum_coe_sort M.B.powerset g

end ClockData

/-! ### The (C9) instance: matrices of the change of basis (`clocks.md` §4) -/

namespace C9

open ClockData

variable {V : Type*} [DecidableEq V]

/-- `Y_k = Λ⁻¹ C_k Λ⁻¹` (`Λ = diag a`). -/
noncomputable def Ymat (M : ClockData V) (A : Finset V) (k : ℕ) : Matrix V V ℝ :=
  fun x y => M.postCov A k x y / (M.a x * M.a y)

/-- `Λ⁻¹ Q_k Λ⁻¹`. -/
noncomputable def Qmat (M : ClockData V) (A : Finset V) (k : ℕ) : Matrix V V ℝ :=
  fun x y => M.quadVar A k x y / (M.a x * M.a y)

/-- `Λ⁻¹ (C P⁺ C) Λ⁻¹`, the main term of `quadVar_expansion` divided by `ε` (`= R Rᵀ`). -/
noncomputable def Pmat (M : ClockData V) (A : Finset V) (k : ℕ) : Matrix V V ℝ :=
  fun x y => (∑ z ∈ M.B, M.postCov A k x z * M.postCov A k z y / M.postMean A k z) /
    (M.a x * M.a y)

end C9

end CritFPTAS.SCClock
