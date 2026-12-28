import CritFPTAS.SCClockAPI

/-!
# snclock node `stepW_restrict` (C37-BLOCK, review item 2)

Node file of the snclock v1 parallel plan (`reports/SCCLOCK-design.md` §10; node-file convention
§10.2): namespace `CritFPTAS.SCClock.N`, main theorem `stepW_restrict` with the binders and conclusion
of the frozen statement `CritFPTAS.SCClock.ClockData.stepW_restrict` (`SCClockNodes.lean:181`) copied
verbatim; no `may_assume` entries, hence no `H_` hypotheses. `stepW_restrict_proof` is the same
theorem under the name requested by the prover task.

Statement: for `B' ⊆ B`, the newly announced set of one thinning step, restricted to `B'`, is the
newly announced set of the step of the experiment observing only `B'`:
`∑_{N ⊆ B, N ∩ B' = N'} P(N | σ = I, A) = P_{B'}(N' | σ = I, A ∩ B')`.

Source: `clocks.md` §10.1, "Given the spins, use independent rate-one clocks at occupied sites of `B`
… Denote the joint record law by `ν` and the product of its block marginals on `B_i` by `π`";
`G1-clocks.md` §6, "each occupied and not yet announced site … is announced independently with
probability `ε`".

Proof. Let `C = (I ∩ B) \ A` (the candidate set of the step), `C' = C ∩ B'`, `C'' = C \ B'`. Since
`B' ⊆ B`, the candidate set of the restricted step is `(I ∩ B') \ (A ∩ B') = C'`. By
`sum_powerset_stepW` the left side is a sum over `N ⊆ C`.
* If `N' ⊄ C'`: every `N ⊆ C` has `N ∩ B' ⊆ C'`, so no term survives; both sides are `0`.
* If `N' ⊆ C'`: the `N ⊆ C` with `N ∩ B' = N'` are in bijection with `C''.powerset`
  (`N ↦ N \ B'`, `N'' ↦ N' ∪ N''`), the weight factors as
  `ε^{|N'|}(1-ε)^{|C' \ N'|} · ε^{|N''|}(1-ε)^{|C'' \ N''|}` (`|N| = |N ∩ B'| + |N \ B'|`,
  `|C \ N| = |(C \ N) ∩ B'| + |(C \ N) \ B'|`), and the `N''`-sum is `1` by `bern_sum C'' ε`.
No hypothesis on `ε` (the identity is polynomial in `ε`).

Reuse: `CritFPTAS.SCClock.ClockData.sum_powerset_stepW`, `CritFPTAS.SCClock.ClockData.bern_sum`
(`SCClock.lean`), `CritFPTAS.SCClock.ClockData.restrictB_B` (`SCClockExtDefs.lean`); Mathlib
`Finset.sum_filter`, `Finset.sum_nbij'`, `Finset.card_inter_add_card_sdiff`, `Finset.mul_sum`,
`Finset.sum_eq_zero`. The bijection `A ↦ A \ 𝓙`, `C ↦ B ∪ C` between `{A ⊆ 𝓘 : A ∩ 𝓙 = B}` and
`(𝓘 \ 𝓙).powerset` is adapted from `CriticalCounting.Walks.Prop31.Top.Alg` `sum_comp_inter`
(`CriticalCounting/Walks/Prop31/Top/Alg.lean:256`), whose summand is a product in an operator
algebra; it is not imported (node-file import convention §10.2).
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCClock.N

open Finset CritFPTAS.SCClock CritFPTAS.SCClock.ClockData

section CD

variable {V : Type*} [DecidableEq V] {M : ClockData V}

/-- The candidate set of the restricted step: `(I ∩ B') \ (A ∩ B') = ((I ∩ B) \ A) ∩ B'` for
`B' ⊆ B`. -/
theorem stepW_restrict_cand {B B' : Finset V} (hB' : B' ⊆ B) (I A : Finset V) :
    (I ∩ B') \ (A ∩ B') = ((I ∩ B) \ A) ∩ B' := by
  ext x
  simp only [mem_sdiff, mem_inter]
  constructor
  · rintro ⟨⟨hxI, hxB'⟩, hxA⟩
    exact ⟨⟨⟨hxI, hB' hxB'⟩, fun h => hxA ⟨h, hxB'⟩⟩, hxB'⟩
  · rintro ⟨⟨⟨hxI, _⟩, hxA⟩, hxB'⟩
    exact ⟨⟨hxI, hxB'⟩, fun h => hxA h.1⟩

/-- Product-Bernoulli weight splits along `B'`: for `N ⊆ C`,
`ε^{|N|}(1-ε)^{|C \ N|} = ε^{|N ∩ B'|}(1-ε)^{|(C ∩ B') \ (N ∩ B')|} ·
ε^{|N \ B'|}(1-ε)^{|(C \ B') \ (N \ B')|}`. -/
theorem stepW_restrict_weight_split (C N B' : Finset V) (ε : ℝ) :
    ε ^ N.card * (1 - ε) ^ (C \ N).card =
      ε ^ (N ∩ B').card * (1 - ε) ^ ((C ∩ B') \ (N ∩ B')).card *
        (ε ^ (N \ B').card * (1 - ε) ^ ((C \ B') \ (N \ B')).card) := by
  have h1 : (C \ N) ∩ B' = (C ∩ B') \ (N ∩ B') := by
    ext x; simp only [mem_sdiff, mem_inter]; tauto
  have h2 : (C \ N) \ B' = (C \ B') \ (N \ B') := by
    ext x; simp only [mem_sdiff]; tauto
  have hN := card_inter_add_card_sdiff N B'
  have hC := card_inter_add_card_sdiff (C \ N) B'
  rw [h1, h2] at hC
  rw [← hN, ← hC, pow_add, pow_add]
  ring

/-- **One step seen on a block** (node form of the frozen `ClockData.stepW_restrict`). -/
theorem stepW_restrict {B' : Finset V} (hB' : B' ⊆ M.B) (I A N' : Finset V) :
    ∑ N ∈ M.B.powerset.filter (fun N => N ∩ B' = N'), M.stepW I A N =
      (M.restrictB B').stepW I (A ∩ B') N' := by
  rw [sum_filter,
    sum_powerset_stepW (M := M) I A (fun N x => if N ∩ B' = N' then x else 0) (fun N => by simp)]
  -- the right side: the restricted step on the candidate set `C ∩ B'`
  have hR : (M.restrictB B').stepW I (A ∩ B') N' =
      if N' ⊆ ((I ∩ M.B) \ A) ∩ B' then
        M.ε ^ N'.card * (1 - M.ε) ^ ((((I ∩ M.B) \ A) ∩ B') \ N').card else 0 := by
    show (if N' ⊆ (I ∩ B') \ (A ∩ B') then
        M.ε ^ N'.card * (1 - M.ε) ^ (((I ∩ B') \ (A ∩ B')) \ N').card else 0) = _
    rw [stepW_restrict_cand hB' I A]
  rw [hR]
  set C := (I ∩ M.B) \ A with hCdef
  split_ifs with hN'
  · -- `N' ⊆ C ∩ B'`: bijection with `(C \ B').powerset`
    have hN'B' : N' ⊆ B' := hN'.trans inter_subset_right
    rw [← sum_filter]
    have hbij : ∑ N ∈ C.powerset.filter (fun N => N ∩ B' = N'),
          M.ε ^ N.card * (1 - M.ε) ^ (C \ N).card =
        ∑ N'' ∈ (C \ B').powerset,
          M.ε ^ N'.card * (1 - M.ε) ^ ((C ∩ B') \ N').card *
            (M.ε ^ N''.card * (1 - M.ε) ^ ((C \ B') \ N'').card) := by
      refine sum_nbij' (fun N => N \ B') (fun N'' => N' ∪ N'') ?_ ?_ ?_ ?_ ?_
      · intro N hN
        simp only [mem_filter, mem_powerset] at hN ⊢
        exact sdiff_subset_sdiff hN.1 (le_refl _)
      · intro N'' hN''
        simp only [mem_filter, mem_powerset] at hN'' ⊢
        refine ⟨union_subset (hN'.trans inter_subset_left) (hN''.trans sdiff_subset), ?_⟩
        ext x
        simp only [mem_inter, mem_union]
        constructor
        · rintro ⟨hx | hx, hxB'⟩
          · exact hx
          · exact absurd hxB' (mem_sdiff.mp (hN'' hx)).2
        · intro hx; exact ⟨Or.inl hx, hN'B' hx⟩
      · intro N hN
        simp only [mem_filter, mem_powerset] at hN
        rw [← hN.2]
        ext x; simp only [mem_union, mem_inter, mem_sdiff]; tauto
      · intro N'' hN''
        simp only [mem_powerset] at hN''
        ext x
        simp only [mem_sdiff, mem_union]
        constructor
        · rintro ⟨hx | hx, hxB'⟩
          · exact absurd (hN'B' hx) hxB'
          · exact hx
        · intro hx; exact ⟨Or.inr hx, (mem_sdiff.mp (hN'' hx)).2⟩
      · intro N hN
        simp only [mem_filter, mem_powerset] at hN
        rw [stepW_restrict_weight_split C N B' M.ε, hN.2]
    rw [hbij, ← mul_sum, bern_sum, mul_one]
  · -- `N' ⊄ C ∩ B'`: no `N ⊆ C` has trace `N'` on `B'`
    refine sum_eq_zero fun N hN => if_neg ?_
    intro h
    apply hN'
    rw [← h]
    exact inter_subset_inter_right (mem_powerset.mp hN)

/-- The same theorem under the name requested by the node task (type verbatim the frozen
`ClockData.stepW_restrict`). -/
theorem stepW_restrict_proof {B' : Finset V} (hB' : B' ⊆ M.B) (I A N' : Finset V) :
    ∑ N ∈ M.B.powerset.filter (fun N => N ∩ B' = N'), M.stepW I A N =
      (M.restrictB B').stepW I (A ∩ B') N' :=
  stepW_restrict hB' I A N'

end CD

end CritFPTAS.SCClock.N
