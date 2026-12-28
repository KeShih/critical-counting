import CritFPTAS.SCClockAPI

/-!
# snclock node `postE_disc_expansion_osc` (posterior DISCOUNT1, oscillation form)

Spin-core shared node CLOCK-DISCRETE, review item 5a (`reports/SCCLOCK-design.md` §§9–10). Node file
of the parallel proving plan (§10.2 convention): namespace `CritFPTAS.SCClock.N`, main theorem
`postE_disc_expansion_osc` with the frozen binders and conclusion of
`SCClockNodes.lean:147` (`CritFPTAS.SCClock.ClockData.postE_disc_expansion_osc`) copied verbatim and
one hypothesis `H_hcE_disc_expansion_osc` appended after them: the frozen statement of
`hcE_disc_expansion_osc` (`SCClockNodes.lean:102`) at `G := M.G`, all other binders quantified
(signature copied from `scratch/snclock/PlanSigs.lean`). `postE_disc_expansion_osc_proof` is the
same theorem under the name requested by the workflow task.

Source of the frozen statement: `clocks.md` §6.1, "Between announcements the relative derivative is
`-∑_z p_z^v U_v(z)`"; `observations.md` §3 (test function `exp(⟨h, X⟩)`); `G1-clocks.md` §6 item 5,
"Each continuous drift identity … holds per step with an `O_n(ε²)` remainder".

Proof: `postE_eq_hcE` at `k` and `k + 1` with `actK_succ` turns the two posterior expectations into
hard-core expectations on `S − N[A]` at activities `actK k` and `disc (actK k) B ε`, of the test
function `J ↦ f (A ∪ J)`; each covariance summand equals the hard-core covariance
(`postE_disc_expansion_osc_cov_eq`: for `z ∉ A`, `occ z (A ∪ J) = occ z J`; for `z ∈ A` both sides
vanish, since `occ z (A ∪ J) = 1` and `z ∉ S − N[A]`); then `H_hcE_disc_expansion_osc` with
`T = avail A`, `C = B`, and `|avail A| ≤ |S|`, `unannOcc_eq`.

Reused (exact names): `ClockData.postE_eq_hcE`, `ClockData.actK_succ`, `ClockData.actK_nonneg`,
`ClockData.union_mem_indep`, `ClockData.mem_avail`, `ClockData.unannOcc_eq`,
`ClockData.postMean_mem_Icc`, `SCClock.hcE_const`, `SCClock.mem_indepSets`, `Finset.card_le_card`,
`Finset.filter_subset`.

Hypotheses: only the frozen ones and the `may_assume` input `H_hcE_disc_expansion_osc`.
-/

set_option linter.unusedSectionVars false

namespace CritFPTAS.SCClock.N

open Finset CritFPTAS.SCClock CritFPTAS.SCClock.ClockData

section CD

variable {V : Type*} [DecidableEq V] {M : ClockData V}

/-- Helper: a hard-core expectation only sees the test function on the independent sets of `G[T]`. -/
theorem postE_disc_expansion_osc_hcE_congr_fun {G : SimpleGraph V} [DecidableRel G.Adj]
    {b : V → ℝ} {T : Finset V} {f g : Finset V → ℝ} (h : ∀ J ∈ indepSets G T, f J = g J) :
    hcE G b T f = hcE G b T g := by
  unfold hcE
  congr 1
  exact sum_congr rfl fun J hJ => by rw [h J hJ]

/-- Helper: each posterior covariance summand is the hard-core covariance on `S − N[A]` at
activities `actK k` of the test function `J ↦ f (A ∪ J)` with `σ_z`. -/
theorem postE_disc_expansion_osc_cov_eq (hM : M.Valid) {A : Finset V}
    (hA : A ∈ indepSets M.G M.S) (k : ℕ) (f : Finset V → ℝ) (z : V) :
    M.postE A k (fun I => f I * occ z I) - M.postE A k f * M.postMean A k z =
      hcCov M.G (M.actK k) (M.avail A) (fun J => f (A ∪ J)) (occ z) := by
  unfold hcCov postMean
  rw [postE_eq_hcE hM hA, postE_eq_hcE hM hA, postE_eq_hcE hM hA]
  by_cases hzA : z ∈ A
  · have h1 : ∀ J : Finset V, occ z (A ∪ J) = 1 := fun J => by simp [occ, hzA]
    have hz0 : ∀ J ∈ indepSets M.G (M.avail A), occ z J = 0 := by
      intro J hJ
      have : z ∉ J := fun h => (mem_avail.mp ((mem_indepSets.mp hJ).1 h)).2.1 hzA
      simp [occ, this]
    simp only [h1, mul_one]
    rw [postE_disc_expansion_osc_hcE_congr_fun (f := fun J => f (A ∪ J) * occ z J)
        (g := fun _ => (0 : ℝ)) (fun J hJ => by rw [hz0 J hJ, mul_zero]),
      postE_disc_expansion_osc_hcE_congr_fun (f := occ z) (g := fun _ => (0 : ℝ)) hz0,
      hcE_const (actK_nonneg hM k), hcE_const (actK_nonneg hM k)]
    ring
  · have h1 : ∀ J : Finset V, occ z (A ∪ J) = occ z J := fun J => by simp [occ, hzA]
    simp only [h1]

/-- **Posterior DISCOUNT1, oscillation form** (node file; frozen statement `SCClockNodes.lean:147`
plus the `may_assume` input `H_hcE_disc_expansion_osc`). For an independent `A ⊆ S`, `2|S|ε ≤ 1` and
`f` with values in `[lo, hi]` on configurations:
`|E_{A,k+1} f − E_{A,k} f + ε ∑_{z ∈ B} Cov_{A,k}(f, σ_z)| ≤ 4 |S| Π_k ε² (hi − lo)`.

Source: `clocks.md` §6.1, "Between announcements the relative derivative is `-∑_z p_z^v U_v(z)`";
`observations.md` §3 (test function `exp(⟨h, X⟩)`); `G1-clocks.md` §6 item 5, "Each continuous drift
identity … holds per step with an `O_n(ε²)` remainder". -/
theorem postE_disc_expansion_osc (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S)
    (hεn : 2 * (M.S.card : ℝ) * M.ε ≤ 1) (k : ℕ) (f : Finset V → ℝ) {lo hi : ℝ}
    (hf : ∀ I ∈ indepSets M.G M.S, lo ≤ f I ∧ f I ≤ hi)
    (H_hcE_disc_expansion_osc : ∀ {b : V → ℝ}, (∀ v, 0 ≤ b v) → ∀ (T C : Finset V)
      (f : Finset V → ℝ) {lo hi : ℝ}, (∀ J ∈ indepSets M.G T, lo ≤ f J ∧ f J ≤ hi) → ∀ {ε : ℝ},
      0 ≤ ε → ε ≤ 1 → 2 * (T.card : ℝ) * ε ≤ 1 →
      |hcE M.G (disc b C ε) T f - hcE M.G b T f + ε * ∑ z ∈ C, hcCov M.G b T f (occ z)| ≤
        4 * (T.card : ℝ) * (∑ z ∈ C, hcOcc M.G b T z) * ε ^ 2 * (hi - lo)) :
    |M.postE A (k + 1) f - M.postE A k f +
        M.ε * ∑ z ∈ M.B, (M.postE A k (fun I => f I * occ z I) - M.postE A k f * M.postMean A k z)| ≤
      4 * (M.S.card : ℝ) * M.unannOcc A k * M.ε ^ 2 * (hi - lo) := by
  have hcov : ∑ z ∈ M.B, (M.postE A k (fun I => f I * occ z I) -
      M.postE A k f * M.postMean A k z) =
        ∑ z ∈ M.B, hcCov M.G (M.actK k) (M.avail A) (fun J => f (A ∪ J)) (occ z) :=
    sum_congr rfl fun z _ => postE_disc_expansion_osc_cov_eq hM hA k f z
  rw [hcov, postE_eq_hcE hM hA, postE_eq_hcE hM hA, actK_succ]
  have hT : ((M.avail A).card : ℝ) ≤ M.S.card := by
    exact_mod_cast card_le_card (filter_subset _ _)
  have hg : ∀ J ∈ indepSets M.G (M.avail A), lo ≤ f (A ∪ J) ∧ f (A ∪ J) ≤ hi :=
    fun J hJ => hf _ (union_mem_indep hA hJ)
  have H := H_hcE_disc_expansion_osc (actK_nonneg hM k) (M.avail A) M.B (fun J => f (A ∪ J)) hg
    hM.eps_nonneg hM.eps_le_one (by nlinarith [hM.eps_nonneg])
  rw [← unannOcc_eq hM hA] at H
  refine H.trans ?_
  have hlohi : 0 ≤ hi - lo := by have := hf A hA; linarith
  have hU : 0 ≤ M.unannOcc A k :=
    sum_nonneg fun z _ => (postMean_mem_Icc hM hA k z).1
  have h0 : 0 ≤ M.unannOcc A k * M.ε ^ 2 * (hi - lo) :=
    mul_nonneg (mul_nonneg hU (sq_nonneg _)) hlohi
  have key := mul_le_mul_of_nonneg_right hT h0
  have e1 : 4 * ((M.avail A).card : ℝ) * M.unannOcc A k * M.ε ^ 2 * (hi - lo) =
      4 * (((M.avail A).card : ℝ) * (M.unannOcc A k * M.ε ^ 2 * (hi - lo))) := by ring
  have e2 : 4 * (M.S.card : ℝ) * M.unannOcc A k * M.ε ^ 2 * (hi - lo) =
      4 * ((M.S.card : ℝ) * (M.unannOcc A k * M.ε ^ 2 * (hi - lo))) := by ring
  rw [e1, e2]
  linarith

/-- The same theorem under the name requested by the workflow task (`…_proof`); type identical to
`postE_disc_expansion_osc` above. -/
theorem postE_disc_expansion_osc_proof (hM : M.Valid) {A : Finset V} (hA : A ∈ indepSets M.G M.S)
    (hεn : 2 * (M.S.card : ℝ) * M.ε ≤ 1) (k : ℕ) (f : Finset V → ℝ) {lo hi : ℝ}
    (hf : ∀ I ∈ indepSets M.G M.S, lo ≤ f I ∧ f I ≤ hi)
    (H_hcE_disc_expansion_osc : ∀ {b : V → ℝ}, (∀ v, 0 ≤ b v) → ∀ (T C : Finset V)
      (f : Finset V → ℝ) {lo hi : ℝ}, (∀ J ∈ indepSets M.G T, lo ≤ f J ∧ f J ≤ hi) → ∀ {ε : ℝ},
      0 ≤ ε → ε ≤ 1 → 2 * (T.card : ℝ) * ε ≤ 1 →
      |hcE M.G (disc b C ε) T f - hcE M.G b T f + ε * ∑ z ∈ C, hcCov M.G b T f (occ z)| ≤
        4 * (T.card : ℝ) * (∑ z ∈ C, hcOcc M.G b T z) * ε ^ 2 * (hi - lo)) :
    |M.postE A (k + 1) f - M.postE A k f +
        M.ε * ∑ z ∈ M.B, (M.postE A k (fun I => f I * occ z I) - M.postE A k f * M.postMean A k z)| ≤
      4 * (M.S.card : ℝ) * M.unannOcc A k * M.ε ^ 2 * (hi - lo) :=
  postE_disc_expansion_osc hM hA hεn k f hf H_hcE_disc_expansion_osc

end CD

end CritFPTAS.SCClock.N
