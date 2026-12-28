import CritFPTAS.SCClkHardLib
import CritFPTAS.snclockFinal

/-!
# CLOCKS-HARD node `unbiased` (proof; obligation `scclkhard`, round 1)

Proves `SCClkHard.UnbiasedStmt d` (`SCClkHardDefs.lean`, node `unbiased` of
`SCClkHardNodes.lean:47`), with exact signature `PlanSig.unbiased` in `CritFPTAS.SCClkHard.N` and
`CritFPTAS.SCClkHard.unbiased_proof` in the skeleton namespace. Source: `proof/clocks.md:530`.

Reused: `SCClock.ClockData.sum_recs_recW_mul`, `SCClock.sum_powerset_biUnion_prod`,
`SCClock.ClockData.bern_sum`, `SCClkHard.L.pairwiseDisjoint_nbH`, `Finset.sum_pow_mul_eq_add_pow`,
`Finset.prod_pow_eq_pow_sum`, `Finset.card_biUnion`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCClkHard
namespace N

open Finset SCScores

/-- Product-Bernoulli expectation of the replaced vacancy indicator on a block (`proof/clocks.md:530`). -/
theorem unbiased_vac_sum {V : Type*} [DecidableEq V] (I B' : Finset V) {p : ℝ} (hp : p ≠ 0) :
    ∑ A ∈ (I ∩ B').powerset,
        p ^ A.card * (1 - p) ^ ((I ∩ B') \ A).card *
          ∏ v ∈ B', (1 - (if v ∈ A then (1 : ℝ) else 0) / p) =
      if I ∩ B' = ∅ then 1 else 0 := by
  have h1 : ∀ A ∈ (I ∩ B').powerset,
      ∏ v ∈ B', (1 - (if v ∈ A then (1 : ℝ) else 0) / p) = (1 - 1 / p) ^ A.card := by
    intro A hA
    have hAB : A ⊆ B' := (mem_powerset.mp hA).trans inter_subset_right
    rw [← prod_subset hAB (fun v _ hvA => by simp [hvA])]
    exact (prod_congr rfl fun v hv => by simp [hv]).trans (prod_const _)
  have h2 : ∀ A ∈ (I ∩ B').powerset,
      p ^ A.card * (1 - p) ^ ((I ∩ B') \ A).card *
          ∏ v ∈ B', (1 - (if v ∈ A then (1 : ℝ) else 0) / p) =
        (p - 1) ^ A.card * (1 - p) ^ ((I ∩ B').card - A.card) := by
    intro A hA
    rw [h1 A hA, card_sdiff_of_subset (mem_powerset.mp hA), mul_right_comm, ← mul_pow]
    have hp1 : p * (1 - 1 / p) = p - 1 := by field_simp [hp]
    rw [hp1]
  rw [sum_congr rfl h2, sum_pow_mul_eq_add_pow]
  have h0 : (p - 1) + (1 - p) = 0 := by ring
  rw [h0]
  by_cases hIB : I ∩ B' = ∅
  · simp [hIB]
  · rw [if_neg hIB, zero_pow (card_ne_zero.mpr (nonempty_iff_ne_empty.mpr hIB))]

/-- Single-block unbiasedness: conditional on `σ = I`, the Bernoulli expectation of `f̂_i` is `f_i` (`proof/clocks.md:530`). -/
theorem unbiased_fhat_sum {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) (u : V → ℝ) {p : ℝ} (hp : p ≠ 0)
    (i : V) (I : Finset V) :
    ∑ A ∈ (I ∩ SCClkRows.nbH P l i).powerset,
        p ^ A.card * (1 - p) ^ ((I ∩ SCClkRows.nbH P l i) \ A).card * fHat P l u p i A =
      fHard P l u i I := by
  unfold fHat fHard
  simp_rw [mul_add, sum_add_distrib]
  have h1 : ∑ A ∈ (I ∩ SCClkRows.nbH P l i).powerset,
      p ^ A.card * (1 - p) ^ ((I ∩ SCClkRows.nbH P l i) \ A).card *
        (1 / ((d : ℝ) - 1) / labB d (u i)) =
      1 / ((d : ℝ) - 1) / labB d (u i) := by
    rw [← sum_mul, SCClock.ClockData.bern_sum, one_mul]
  have h2 : ∑ A ∈ (I ∩ SCClkRows.nbH P l i).powerset,
      p ^ A.card * (1 - p) ^ ((I ∩ SCClkRows.nbH P l i) \ A).card *
        (labActD d (u i) * ∏ v ∈ SCClkRows.nbH P l i,
          (1 - (if v ∈ A then (1 : ℝ) else 0) / p)) =
      labActD d (u i) * (if I ∩ SCClkRows.nbH P l i = ∅ then 1 else 0) := by
    rw [show (∑ A ∈ (I ∩ SCClkRows.nbH P l i).powerset,
          p ^ A.card * (1 - p) ^ ((I ∩ SCClkRows.nbH P l i) \ A).card *
            (labActD d (u i) * ∏ v ∈ SCClkRows.nbH P l i,
              (1 - (if v ∈ A then (1 : ℝ) else 0) / p))) =
        labActD d (u i) * ∑ A ∈ (I ∩ SCClkRows.nbH P l i).powerset,
          p ^ A.card * (1 - p) ^ ((I ∩ SCClkRows.nbH P l i) \ A).card *
            ∏ v ∈ SCClkRows.nbH P l i, (1 - (if v ∈ A then (1 : ℝ) else 0) / p) from by
      rw [mul_sum]
      refine sum_congr rfl fun A _ => by ring]
    rw [unbiased_vac_sum I (SCClkRows.nbH P l i) hp]
  rw [h1, h2]

/-- Multi-block unbiasedness: conditional on `σ = I`, the Bernoulli expectation of `∏_{i∈D} f̂_i` is `∏_{i∈D} f_i` (`proof/clocks.md:530`). -/
theorem unbiased_prod_sum {V : Type*} [Fintype V] [DecidableEq V] {d : ℕ}
    (P : DirectedProblem V d) (l : List V) (u : V → ℝ) {p : ℝ} (hp : p ≠ 0)
    {D : Finset V} (hD : D ⊆ sepRoots P l) (I : Finset V) :
    ∑ A ∈ (I ∩ hardB P l).powerset,
        p ^ A.card * (1 - p) ^ ((I ∩ hardB P l) \ A).card *
          ∏ i ∈ D, fHat P l u p i A =
      ∏ i ∈ D, fHard P l u i I := by
  set J := sepRoots P l
  set Cs : V → Finset V := fun i => I ∩ SCClkRows.nbH P l i
  have hIB : I ∩ hardB P l = J.biUnion Cs := by
    ext x
    simp only [mem_inter, hardB, mem_biUnion, Cs, J]
    exact ⟨fun ⟨hxI, i, hi, hxi⟩ => ⟨i, hi, hxI, hxi⟩,
      fun ⟨i, hi, hxI, hxi⟩ => ⟨hxI, i, hi, hxi⟩⟩
  have hdisj : (J : Set V).PairwiseDisjoint Cs := fun i hi j hj hij =>
    (L.pairwiseDisjoint_nbH P l hi hj hij).mono inter_subset_right inter_subset_right
  set h : V → Finset V → ℝ := fun i A =>
    p ^ A.card * (1 - p) ^ (Cs i \ A).card * (if i ∈ D then fHat P l u p i A else 1)
  have hcongr : ∀ A ∈ (J.biUnion Cs).powerset,
      p ^ A.card * (1 - p) ^ ((J.biUnion Cs) \ A).card * ∏ i ∈ D, fHat P l u p i A =
        ∏ i ∈ J, h i (A ∩ Cs i) := by
    intro A hA
    have hAsub : A ⊆ J.biUnion Cs := mem_powerset.mp hA
    have hA_eq : A = J.biUnion (fun i => A ∩ Cs i) := by
      ext x
      simp only [mem_biUnion, mem_inter]
      exact ⟨fun hx => by
        obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp (hAsub hx)
        exact ⟨i, hi, hx, hxi⟩, fun ⟨_, _, hx, _⟩ => hx⟩
    have hA_card : A.card = ∑ i ∈ J, (A ∩ Cs i).card := by
      conv_lhs => rw [hA_eq]
      exact card_biUnion fun i hi j hj hij =>
        (hdisj hi hj hij).mono inter_subset_right inter_subset_right
    have hsdiff_eq : J.biUnion Cs \ A = J.biUnion (fun i => Cs i \ (A ∩ Cs i)) := by
      ext x
      simp only [mem_sdiff, mem_biUnion, mem_inter]
      constructor
      · rintro ⟨⟨i, hi, hxi⟩, hxA⟩
        exact ⟨i, hi, hxi, fun hx => hxA hx.1⟩
      · rintro ⟨i, hi, hxi, hx⟩
        exact ⟨⟨i, hi, hxi⟩, fun hxA => hx ⟨hxA, hxi⟩⟩
    have hsdiff_card : (J.biUnion Cs \ A).card = ∑ i ∈ J, (Cs i \ (A ∩ Cs i)).card := by
      rw [hsdiff_eq]
      exact card_biUnion fun i hi j hj hij =>
        (hdisj hi hj hij).mono sdiff_subset sdiff_subset
    have hA_I : A ⊆ I := fun x hx => by
      obtain ⟨i, _, hxi⟩ := mem_biUnion.mp (hAsub hx)
      exact (mem_inter.mp hxi).1
    have hfhat : ∀ i ∈ D, fHat P l u p i A = fHat P l u p i (A ∩ Cs i) := by
      intro i _
      unfold fHat
      congr 2
      refine prod_congr rfl fun v hv => ?_
      have hviff : v ∈ A ↔ v ∈ A ∩ Cs i :=
        ⟨fun hvA => mem_inter.mpr ⟨hvA, mem_inter.mpr ⟨hA_I hvA, hv⟩⟩,
          fun hvA => (mem_inter.mp hvA).1⟩
      by_cases hvA : v ∈ A
      · rw [if_pos hvA, if_pos (hviff.mp hvA)]
      · rw [if_neg hvA, if_neg (fun h => hvA (hviff.mpr h))]
    have hprod_fhat : ∏ i ∈ D, fHat P l u p i A =
        ∏ i ∈ J, (if i ∈ D then fHat P l u p i (A ∩ Cs i) else 1) := by
      rw [← prod_subset hD (fun i _ hiD => if_neg hiD)]
      refine prod_congr rfl fun i hi => by rw [if_pos hi, hfhat i hi]
    rw [hA_card, hsdiff_card, ← prod_pow_eq_pow_sum, ← prod_pow_eq_pow_sum, hprod_fhat,
      ← prod_mul_distrib, ← prod_mul_distrib]
  rw [hIB, sum_congr rfl hcongr, SCClock.sum_powerset_biUnion_prod J Cs hdisj h]
  have hfac : ∀ i ∈ J, ∑ A ∈ (Cs i).powerset, h i A = if i ∈ D then fHard P l u i I else 1 := by
    intro i _
    by_cases hiD : i ∈ D
    · simp only [h, if_pos hiD]
      exact unbiased_fhat_sum P l u hp i I
    · simp only [h, if_neg hiD, mul_one]
      exact SCClock.ClockData.bern_sum (Cs i) p
  rw [prod_congr rfl hfac, ← prod_subset hD (fun i _ hiD => if_neg hiD)]
  exact prod_congr rfl fun i hi => if_pos hi

set_option linter.unusedVariables false in
/-- **unbiased** (frozen `UnbiasedStmt`; `proof/clocks.md:530`). -/
theorem unbiased {d : ℕ} (hd : 2 ≤ d) : UnbiasedStmt d := by
  intro V _ _ P l u _hu ε hε0 hε1 K hK D hD
  set M := hardExp P l u ε
  set pK := 1 - (1 - ε) ^ K
  have hpK_ne : pK ≠ 0 := by
    have hlt : (1 - ε) ^ K < 1 := pow_lt_one₀ (by linarith) (by linarith) (Nat.ne_of_gt hK)
    linarith
  have h1pK : 1 - pK = (1 - ε) ^ K := by ring
  have hswap : ∑ r ∈ M.recs K, M.recordProb r *
        ∏ i ∈ D, fHat P l u pK i (SCClock.annSet r) =
      ∑ I ∈ indepSets M.G M.S, M.gibbs I *
        ∑ r ∈ M.recs K, M.recW I r * ∏ i ∈ D, fHat P l u pK i (SCClock.annSet r) := by
    simp_rw [SCClock.ClockData.recordProb, sum_mul, mul_assoc]
    rw [sum_comm]
    refine sum_congr rfl fun I _ => by rw [mul_sum]
  rw [hswap]
  have hinner : ∀ I ∈ indepSets M.G M.S,
      ∑ r ∈ M.recs K, M.recW I r * ∏ i ∈ D, fHat P l u pK i (SCClock.annSet r) =
        ∏ i ∈ D, fHard P l u i I := by
    intro I _
    rw [SCClock.ClockData.sum_recs_recW_mul (M := M) I K
      (fun A => ∏ i ∈ D, fHat P l u pK i A)]
    change ∑ A ∈ (I ∩ hardB P l).powerset,
        pK ^ A.card * ((1 - ε) ^ K) ^ ((I ∩ hardB P l) \ A).card *
          ∏ i ∈ D, fHat P l u pK i A =
      ∏ i ∈ D, fHard P l u i I
    rw [← h1pK]
    exact unbiased_prod_sum P l u hpK_ne hD I
  rw [sum_congr rfl fun I hI => by rw [hinner I hI]]
  unfold SCClock.hcE
  rw [sum_div]
  refine sum_congr rfl fun I hI => ?_
  unfold SCClock.ClockData.gibbs
  have hI' : I ∈ indepSets M.G M.S := hI
  rw [if_pos hI']
  exact div_mul_eq_mul_div _ _ _

end N

/-- **unbiased_proof** (frozen `UnbiasedStmt` in the skeleton namespace; `proof/clocks.md:530`). -/
theorem unbiased_proof {d : ℕ} (hd : 2 ≤ d) : UnbiasedStmt d :=
  N.unbiased hd

end SCClkHard
end CritFPTAS
