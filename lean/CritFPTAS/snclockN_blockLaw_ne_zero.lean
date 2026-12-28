import CritFPTAS.SCClockAPI

/-!
# snclock node `blockLaw_ne_zero` (C37-BLOCK, review item 2)

Node file of the snclock v1 parallel plan (`reports/SCCLOCK-design.md` §10; node-file convention
§10.2): namespace `CritFPTAS.SCClock.N`.

* `N.blockLaw_ne_zero` carries the binders and conclusion of the frozen statement
  `CritFPTAS.SCClock.ClockData.blockLaw_ne_zero` (`SCClockNodes.lean:261`) verbatim, followed by the
  single `may_assume` hypothesis `H_recordProb_restrict` (the frozen `recordProb_restrict` with `V`,
  `M` fixed and every other binder quantified; signature copied from `scratch/snclock/PlanSigs.lean`
  l. 178–186). This is the form the assembly (`snclockFinal.lean`, design log §10.4) calls with the
  named argument `(H_recordProb_restrict := …)`.
* `N.blockLaw_ne_zero_proof` has type **verbatim the frozen statement, with no extra hypothesis**:
  it is proved directly (per configuration), so it does not depend on `recordProb_restrict` at all.
  The assembly may use either.

Statement (**`ν ≪ π`**): if every block lies in `B`, a record of positive `ν`-probability has
positive `π`-probability, so `dν/dπ` is defined on the support of `ν`.

Source: `clocks.md` §10.1, "The two record laws are mutually absolutely continuous" (the direction
used by `E_ν(dν/dπ)^{c₀}`).

Proof of `N.blockLaw_ne_zero` (planner's hint). `π(r) = ∏_{i ∈ J} P_{B_i}(r|B_i)`
(`prod_ne_zero_iff`); for `i ∈ J`, `H_recordProb_restrict (hBs i hi) k _ (recRestrict_mem_recs …)`
writes `P_{B_i}(r|B_i)` as the sum of `ν(r̃)` over the records `r̃` with `r̃|B_i = r|B_i`; `r` is one
of them, all terms are `≥ 0` (`recordProb_nonneg`), so the sum is `≥ ν(r) > 0`
(`single_le_sum`, `h0`).

Proof of `N.blockLaw_ne_zero_proof` (direct). `ν(r) ≠ 0` gives a configuration `I` with
`gibbs I · recW I r ≠ 0` (`exists_ne_zero_of_sum_ne_zero`). Per step, `stepW I A N ≠ 0` implies
`stepW_{B'} I (A ∩ B') (N ∩ B') ≠ 0` for `B' ⊆ B` (`blockLaw_ne_zero_stepW`: the support condition
restricts, and the two exponents can only decrease — `card_le_card`); by induction on the record
(`blockLaw_ne_zero_recW`, with `annSet_recRestrict`) `recW_{B'} I (r|B') ≠ 0`. The block experiment
has the same configuration law (`restrictB` changes only `B`), so `P_{B'}(r|B') ≥ gibbs I ·
recW_{B'} I (r|B') > 0` (`single_le_sum`; terms `≥ 0` by `recW_nonneg` and the nonnegativity of
`gibbs`, as in `recordProb_nonneg`). The hypothesis `hr` is not needed by this proof (it is used by
`N.blockLaw_ne_zero`).

No hypotheses beyond the frozen ones (and, for `N.blockLaw_ne_zero`, `H_recordProb_restrict`);
standard axioms.

Reuse: `CritFPTAS.SCClock.ClockData.recordProb_nonneg`, `recW_nonneg` (`SCClockEst.lean`),
`CritFPTAS.SCClock.ClockData.recRestrict_mem_recs`, `annSet_recRestrict`, `restrictB_B`
(`SCClockExtDefs.lean`), `CritFPTAS.SCClock.Zw_pos` (`SCClockHC.lean`, via the proof pattern of
`recordProb_nonneg`); Mathlib `Finset.prod_ne_zero_iff`, `Finset.single_le_sum`,
`Finset.exists_ne_zero_of_sum_ne_zero`, `Finset.card_le_card`, `mul_ne_zero_iff`, `pow_ne_zero`,
`zero_pow`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCClock.N

open Finset CritFPTAS.SCClock CritFPTAS.SCClock.ClockData

section CD

variable {V : Type*} [DecidableEq V] {M : ClockData V}

/-- **`ν ≪ π`** (node form: frozen statement of `CritFPTAS.SCClock.ClockData.blockLaw_ne_zero` plus
the `may_assume` hypothesis `H_recordProb_restrict`). If every block lies in `B`, a record of
positive `ν`-probability has positive `π`-probability, so `dν/dπ` is defined on the support of `ν`.

Source: `clocks.md` §10.1, "The two record laws are mutually absolutely continuous" (the direction
used by `E_ν(dν/dπ)^{c₀}`). -/
theorem blockLaw_ne_zero (hM : M.Valid) {ι : Type*} (J : Finset ι) (Bs : ι → Finset V)
    (hBs : ∀ i ∈ J, Bs i ⊆ M.B) {k : ℕ} {r : List (Finset V)} (hr : r ∈ M.recs k)
    (h0 : M.recordProb r ≠ 0)
    (H_recordProb_restrict : ∀ {B' : Finset V}, B' ⊆ M.B → ∀ (k : ℕ) (r' : List (Finset V)),
      r' ∈ (M.restrictB B').recs k →
      ∑ r ∈ (M.recs k).filter (fun r => recRestrict B' r = r'), M.recordProb r =
        (M.restrictB B').recordProb r') :
    M.blockLaw J Bs r ≠ 0 := by
  have hpos : 0 < M.recordProb r := lt_of_le_of_ne (recordProb_nonneg hM r) (Ne.symm h0)
  unfold ClockData.blockLaw
  rw [prod_ne_zero_iff]
  intro i hi
  rw [← H_recordProb_restrict (hBs i hi) k _ (recRestrict_mem_recs (Bs i) hr)]
  have hmem : r ∈ (M.recs k).filter (fun r' => recRestrict (Bs i) r' = recRestrict (Bs i) r) :=
    mem_filter.mpr ⟨hr, rfl⟩
  have hle : M.recordProb r ≤
      ∑ r' ∈ (M.recs k).filter (fun r' => recRestrict (Bs i) r' = recRestrict (Bs i) r),
        M.recordProb r' :=
    single_le_sum (fun r' _ => recordProb_nonneg hM r') hmem
  exact (lt_of_lt_of_le hpos hle).ne'

/-! ### Direct (unconditional) proof -/

/-- Helper: a nonzero power stays nonzero when the exponent decreases. -/
theorem blockLaw_ne_zero_pow {a : ℝ} {m n : ℕ} (h : a ^ m ≠ 0) (hnm : n ≤ m) : a ^ n ≠ 0 := by
  by_cases ha : a = 0
  · subst ha
    have hm : m = 0 := by
      by_contra hm
      exact h (zero_pow hm)
    have hn : n = 0 := by omega
    rw [hn, pow_zero]
    exact one_ne_zero
  · exact pow_ne_zero n ha

/-- Helper (one step seen on a block, support form): for `B' ⊆ B`, a newly announced set `N` of
positive probability given `σ = I`, `A` restricts to a newly announced set `N ∩ B'` of positive
probability in the experiment observing only `B'`, given `σ = I`, `A ∩ B'`. -/
theorem blockLaw_ne_zero_stepW {B' : Finset V} (hB' : B' ⊆ M.B) {I A N : Finset V}
    (h : M.stepW I A N ≠ 0) : (M.restrictB B').stepW I (A ∩ B') (N ∩ B') ≠ 0 := by
  unfold ClockData.stepW at h ⊢
  by_cases hN : N ⊆ (I ∩ M.B) \ A
  · rw [if_pos hN] at h
    have hN' : N ∩ B' ⊆ (I ∩ B') \ (A ∩ B') := by
      intro x hx
      have hxN := (mem_inter.mp hx).1
      have hxB' := (mem_inter.mp hx).2
      have hx' := hN hxN
      simp only [mem_sdiff, mem_inter] at hx' ⊢
      exact ⟨⟨hx'.1.1, hxB'⟩, fun h' => hx'.2 h'.1⟩
    have hsub : ((I ∩ B') \ (A ∩ B')) \ (N ∩ B') ⊆ ((I ∩ M.B) \ A) \ N := by
      intro x hx
      simp only [mem_sdiff, mem_inter] at hx ⊢
      exact ⟨⟨⟨hx.1.1.1, hB' hx.1.1.2⟩, fun h' => hx.1.2 ⟨h', hx.1.1.2⟩⟩,
        fun h' => hx.2 ⟨h', hx.1.1.2⟩⟩
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp h
    split_ifs with hc
    · exact mul_ne_zero (blockLaw_ne_zero_pow h1 (card_le_card inter_subset_left))
        (blockLaw_ne_zero_pow h2 (card_le_card hsub))
    · exact absurd hN' hc
  · rw [if_neg hN] at h
    exact absurd rfl h

/-- Helper (record seen on a block, support form): for `B' ⊆ B`, a record of positive probability
given `σ = I` restricts to a record of positive probability given `σ = I` in the experiment
observing only `B'`. -/
theorem blockLaw_ne_zero_recW {B' : Finset V} (hB' : B' ⊆ M.B) (I : Finset V) :
    ∀ r : List (Finset V), M.recW I r ≠ 0 → (M.restrictB B').recW I (recRestrict B' r) ≠ 0
  | [] => fun _ => by
    show (1 : ℝ) ≠ 0
    exact one_ne_zero
  | N :: r => fun h => by
    change M.recW I r * M.stepW I (annSet r) N ≠ 0 at h
    show (M.restrictB B').recW I (recRestrict B' r) *
        (M.restrictB B').stepW I (annSet (recRestrict B' r)) (N ∩ B') ≠ 0
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp h
    rw [annSet_recRestrict]
    exact mul_ne_zero (blockLaw_ne_zero_recW hB' I r h1) (blockLaw_ne_zero_stepW hB' h2)

/-- Helper: the configuration law is nonnegative (the argument of `recordProb_nonneg`). -/
theorem blockLaw_ne_zero_gibbs_nonneg (hM : M.Valid) (I : Finset V) : 0 ≤ M.gibbs I := by
  unfold ClockData.gibbs
  split_ifs
  · exact div_nonneg (prod_nonneg fun v _ => hM.a_nonneg v) (Zw_pos (G := M.G) hM.a_nonneg _).le
  · exact le_refl 0

set_option linter.unusedVariables false in
/-- **`ν ≪ π`** (type verbatim the frozen `CritFPTAS.SCClock.ClockData.blockLaw_ne_zero`; proved
directly, without `may_assume` hypotheses). If every block lies in `B`, a record of positive
`ν`-probability has positive `π`-probability, so `dν/dπ` is defined on the support of `ν`.

Source: `clocks.md` §10.1, "The two record laws are mutually absolutely continuous" (the direction
used by `E_ν(dν/dπ)^{c₀}`). -/
theorem blockLaw_ne_zero_proof (hM : M.Valid) {ι : Type*} (J : Finset ι) (Bs : ι → Finset V)
    (hBs : ∀ i ∈ J, Bs i ⊆ M.B) {k : ℕ} {r : List (Finset V)} (hr : r ∈ M.recs k)
    (h0 : M.recordProb r ≠ 0) : M.blockLaw J Bs r ≠ 0 := by
  unfold ClockData.blockLaw
  rw [prod_ne_zero_iff]
  intro i hi
  obtain ⟨I, hI, hne⟩ := exists_ne_zero_of_sum_ne_zero h0
  obtain ⟨hg, hw⟩ := mul_ne_zero_iff.mp hne
  have hw' := blockLaw_ne_zero_recW (hBs i hi) I r hw
  have hpos : 0 < M.gibbs I * (M.restrictB (Bs i)).recW I (recRestrict (Bs i) r) :=
    lt_of_le_of_ne
      (mul_nonneg (blockLaw_ne_zero_gibbs_nonneg hM I)
        (recW_nonneg (restrictB_valid hM (Bs i)) I _))
      (Ne.symm (mul_ne_zero hg hw'))
  have hle : M.gibbs I * (M.restrictB (Bs i)).recW I (recRestrict (Bs i) r) ≤
      (M.restrictB (Bs i)).recordProb (recRestrict (Bs i) r) := by
    unfold ClockData.recordProb
    exact single_le_sum (f := fun I' => (M.restrictB (Bs i)).gibbs I' *
        (M.restrictB (Bs i)).recW I' (recRestrict (Bs i) r))
      (fun I' _ => mul_nonneg (blockLaw_ne_zero_gibbs_nonneg hM I')
        (recW_nonneg (restrictB_valid hM (Bs i)) I' _)) hI
  exact (lt_of_lt_of_le hpos hle).ne'

end CD

end CritFPTAS.SCClock.N
