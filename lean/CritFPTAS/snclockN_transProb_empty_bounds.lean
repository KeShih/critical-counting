import CritFPTAS.SCClockAPI

/-!
# CLOCK-DISCRETE node `transProb_empty_bounds` (API-EXPORT, review item 3)

Node file of the snclock v1 parallel plan (`reports/SCCLOCK-design.md` §10; node-file convention
§10.2): namespace `CritFPTAS.SCClock.N`, main theorem `transProb_empty_bounds` with the binders and
conclusion of the frozen statement `CritFPTAS.SCClock.ClockData.transProb_empty_bounds`
(`SCClockNodes.lean:164`) copied verbatim; no `may_assume` entries, hence no `H_` hypotheses.
`transProb_empty_bounds_proof` is the same theorem under the name requested by the prover task.

Proof. Write `m_I = |(I ∩ B) \ A|`. One thinning step at `N = ∅` has weight `(1 − ε)^{m_I}`
(`transProb_empty_bounds_stepW_empty`), and `Π_k = ∑_I π(I) m_I` (`transProb_empty_bounds_unannOcc`,
the identity `hPi` inside the proof of `announce_two_le`). With `∑_I π(I) = 1` (`sum_postLaw`),
`w_∅ − (1 − εΠ_k) = ∑_I π(I) ((1 − ε)^{m_I} − (1 − ε m_I))`. Termwise, for `0 ≤ ε ≤ 1`:
`0 ≤ (1 − ε)^m − (1 − mε)` (Bernoulli, `one_add_mul_le_pow` at `−ε ≥ −2`) and
`(1 − ε)^m − (1 − mε) ≤ m²ε² ≤ |S| m ε²` (`one_sub_pow_le_quad`; `m_I ≤ |S|` whenever `π(I) ≠ 0`,
because then `I ⊆ S`). Summing against `π ≥ 0` (`postLaw_nonneg`) gives both bounds. No hypothesis
beyond the frozen ones (`M.Valid`, `A` independent) is used.

Reuse: `CritFPTAS.SCClock.ClockData.sum_postLaw`, `postLaw_nonneg` (`SCClockEst`),
`CritFPTAS.SCClock.sum_occ_eq_card`, `CritFPTAS.SCClock.one_sub_pow_le_quad` (`SCClockHC`); the
`hPi` computation and the support argument `I ⊆ S` are copied from the proof of
`CritFPTAS.SCClock.ClockData.announce_two_le` (`SCClockEst.lean:277`); the Bernoulli step follows
`CritFPTAS.SCClock.disc_factor_bounds` (`SCClockHC.lean:297`, not applicable directly: it needs
`2|T|ε ≤ 1`, which the frozen statement does not assume); Mathlib `one_add_mul_le_pow`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCClock.N

open Finset CritFPTAS.SCClock CritFPTAS.SCClock.ClockData

section CD

variable {V : Type*} [DecidableEq V] {M : ClockData V}

/-- One thinning step announcing nothing: `P(N = ∅ | σ = I, A) = (1 − ε)^{|(I ∩ B) \ A|}`. -/
theorem transProb_empty_bounds_stepW_empty (I A : Finset V) :
    M.stepW I A ∅ = (1 - M.ε) ^ ((I ∩ M.B) \ A).card := by
  unfold stepW
  rw [if_pos (empty_subset _), card_empty, pow_zero, one_mul, sdiff_empty]

/-- `Π_k = ∑_I π_{A,k}(I) |(I ∩ B) \ A|` (the identity `hPi` in the proof of `announce_two_le`). -/
theorem transProb_empty_bounds_unannOcc (A : Finset V) (k : ℕ) :
    M.unannOcc A k = ∑ I ∈ indepSets M.G M.S,
      M.postLaw A k I * (((I ∩ M.B) \ A).card : ℝ) := by
  unfold unannOcc postMean postE
  rw [sum_comm]
  refine sum_congr rfl fun I _ => ?_
  rw [← mul_sum, sum_occ_eq_card]
  congr 3
  ext u; simp only [mem_inter, mem_sdiff]; tauto

/-- Termwise bounds: for `0 ≤ ε ≤ 1` and `m ≤ s`,
`0 ≤ (1 − ε)^m − (1 − εm) ≤ ε² s m`. -/
theorem transProb_empty_bounds_term {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) {m : ℕ} {s : ℝ}
    (hms : (m : ℝ) ≤ s) :
    0 ≤ (1 - ε) ^ m - (1 - ε * m) ∧ (1 - ε) ^ m - (1 - ε * m) ≤ ε ^ 2 * s * m := by
  constructor
  · have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -ε by linarith) m
    have e : (1 : ℝ) + -ε = 1 - ε := by ring
    rw [e] at h
    nlinarith
  · have h := one_sub_pow_le_quad hε0 hε1 m
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h2 : (m : ℝ) ^ 2 * ε ^ 2 ≤ ε ^ 2 * s * m := by
      have := mul_le_mul_of_nonneg_left hms (mul_nonneg (sq_nonneg ε) hm)
      nlinarith
    linarith

/-- **No-announcement weight.** For an independent `A ⊆ S`:
`0 ≤ w_∅ − (1 − εΠ_k) ≤ ε² |S| Π_k`, `w_∅ = P(N_{k+1} = ∅ | F_k)`.

Source: review item 3, "The no-announcement weight expansion `w_empty = 1 - eps Pi_k +
O(eps^2 |S| Pi_k)` is missing entirely; the drift of `l` in (C37) and the `N = empty` case of (C18)
need it"; `clocks.md` §10.1, "The log likelihood `ℓ_s` … has … derivative `−∑_y(p_y − p̄_y)` between
jumps". -/
theorem transProb_empty_bounds (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S)
    (k : ℕ) :
    0 ≤ M.transProb A k ∅ - (1 - M.ε * M.unannOcc A k) ∧
      M.transProb A k ∅ - (1 - M.ε * M.unannOcc A k) ≤
        M.ε ^ 2 * (M.S.card : ℝ) * M.unannOcc A k := by
  have hε0 := hM.eps_nonneg
  have hε1 := hM.eps_le_one
  have h1 := sum_postLaw hM hA k
  have hPi := transProb_empty_bounds_unannOcc (M := M) A k
  set m : Finset V → ℕ := fun I => ((I ∩ M.B) \ A).card with hm
  have hdiff : M.transProb A k ∅ - (1 - M.ε * M.unannOcc A k) =
      ∑ I ∈ indepSets M.G M.S, M.postLaw A k I * ((1 - M.ε) ^ m I - (1 - M.ε * (m I : ℝ))) := by
    have e : ∀ I ∈ indepSets M.G M.S,
        M.postLaw A k I * ((1 - M.ε) ^ m I - (1 - M.ε * (m I : ℝ))) =
          M.postLaw A k I * M.stepW I A ∅ - M.postLaw A k I +
            M.ε * (M.postLaw A k I * (m I : ℝ)) := by
      intro I _
      rw [transProb_empty_bounds_stepW_empty]
      ring
    rw [sum_congr rfl e, sum_add_distrib, sum_sub_distrib, ← mul_sum, h1, hPi]
    unfold transProb
    ring
  -- on the support of `π`, `m_I ≤ |S|`
  have hsupp : ∀ I ∈ indepSets M.G M.S, M.postLaw A k I ≠ 0 → (m I : ℝ) ≤ M.S.card := by
    intro I _ h0
    have hIS : I ⊆ M.S := by
      unfold postLaw at h0
      split_ifs at h0 with h
      · exact (mem_indepSets.mp h.2).1
      · exact absurd rfl h0
    exact_mod_cast card_le_card (fun u hu => hIS (mem_inter.mp (mem_sdiff.mp hu).1).1)
  rw [hdiff]
  constructor
  · refine sum_nonneg fun I hI => ?_
    have hp := postLaw_nonneg hM A k I
    by_cases h0 : M.postLaw A k I = 0
    · rw [h0, zero_mul]
    · exact mul_nonneg hp (transProb_empty_bounds_term hε0 hε1 (hsupp I hI h0)).1
  · rw [hPi, mul_sum]
    refine sum_le_sum fun I hI => ?_
    have hp := postLaw_nonneg hM A k I
    by_cases h0 : M.postLaw A k I = 0
    · rw [h0]; simp
    · have ht := (transProb_empty_bounds_term hε0 hε1 (hsupp I hI h0)).2
      calc M.postLaw A k I * ((1 - M.ε) ^ m I - (1 - M.ε * (m I : ℝ)))
          ≤ M.postLaw A k I * (M.ε ^ 2 * (M.S.card : ℝ) * (m I : ℝ)) :=
            mul_le_mul_of_nonneg_left ht hp
        _ = M.ε ^ 2 * (M.S.card : ℝ) * (M.postLaw A k I * (m I : ℝ)) := by ring

/-- **No-announcement weight** (name requested by the prover task; identical to
`transProb_empty_bounds`). For an independent `A ⊆ S`:
`0 ≤ w_∅ − (1 − εΠ_k) ≤ ε² |S| Π_k`, `w_∅ = P(N_{k+1} = ∅ | F_k)`.

Source: review item 3, "The no-announcement weight expansion `w_empty = 1 - eps Pi_k +
O(eps^2 |S| Pi_k)` is missing entirely; the drift of `l` in (C37) and the `N = empty` case of (C18)
need it"; `clocks.md` §10.1, "The log likelihood `ℓ_s` … has … derivative `−∑_y(p_y − p̄_y)` between
jumps". -/
theorem transProb_empty_bounds_proof (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S)
    (k : ℕ) :
    0 ≤ M.transProb A k ∅ - (1 - M.ε * M.unannOcc A k) ∧
      M.transProb A k ∅ - (1 - M.ε * M.unannOcc A k) ≤
        M.ε ^ 2 * (M.S.card : ℝ) * M.unannOcc A k :=
  transProb_empty_bounds hM hA k

end CD

end CritFPTAS.SCClock.N
