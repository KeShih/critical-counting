import CriticalCounting.HardCore.Seeds.Records

/-!
# Extracting one root value from regression on seed records

At time zero the padded transition is deterministic. Consequently the quantile seed
alphabet is a singleton, even though the *future* calendars are not. The mean-error
theorem does not assume time-zero test invariance. Its evaluation corollary uses only
invariance under changing the future calendar, not an extra constant-root hypothesis.
-/
noncomputable section
set_option linter.unusedSectionVars false

namespace CriticalCounting
open Real Finset

lemma abs_weighted_mean_le_wnorm {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hm : ∑ x, μ x = 1) (f : Ω → ℝ) :
    |∑ x, μ x * f x| ≤ wnorm μ f := by
  let m := ∑ x, μ x * f x
  have hv : 0 ≤ ∑ x, (μ x * f x ^ 2 - 2 * m * (μ x * f x) + m ^ 2 * μ x) := by
    refine Finset.sum_nonneg fun x _ => ?_
    have h := mul_nonneg (hμ x) (sq_nonneg (f x - m))
    convert h using 1
    ring
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hm] at hv
  rw [wnorm, ← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt
  dsimp [m] at hv
  linarith

namespace Seeds

/-- A family of copies of a deterministic law has just the single atom at zero. -/
lemma atom_eq_zero_of_dirac {β ι : Type*} [Fintype β] [LinearOrder β] [Fintype ι]
    {Q : ι → β → ℝ} (z : β) (hQ : ∀ i k, Q i k = if z = k then 1 else 0)
    {b : ℝ} (hb : b ∈ atoms Q) : b = 0 := by
  obtain ⟨hb', _, hlt⟩ := mem_filter.mp hb
  have hs (i : ι) (T : Finset β) : (∑ k ∈ T, Q i k) = 0 ∨ (∑ k ∈ T, Q i k) = 1 := by
    simp only [hQ, Finset.sum_ite_eq]
    split_ifs <;> simp
  have h01 : b = 0 ∨ b = 1 := by
    simp only [bps, mem_insert, mem_biUnion, mem_union, mem_image] at hb'
    rcases hb' with h | h | ⟨i, _, h | h⟩
    · exact Or.inl h
    · exact Or.inr h
    · obtain ⟨k, _, hk⟩ := h
      rw [← hk]
      exact hs i (univ.filter (· < k))
    · obtain ⟨k, _, hk⟩ := h
      rw [← hk]
      exact hs i (univ.filter (· ≤ k))
  exact h01.resolve_right (ne_of_lt hlt)

end Seeds

namespace PortNumbering

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
  {d : ℕ} (P : PortNumbering G d)

/-- Time-zero current seeds, unlike the next calendars, have no randomness. -/
theorem seed_eq_default_zero (s : HState V d) (σ : P.Sd s 0) : σ = P.defaultSeed s 0 := by
  funext j
  apply Subtype.ext
  change (σ j).1 = 0
  have hj : j.val + 1 = 2 ^ padExp 0 := by
    have h := j.isLt
    simp only [padExp, Nat.clog_zero_right, pow_zero] at h ⊢
    omega
  refine Seeds.atom_eq_zero_of_dirac (Q := Seeds.famF (P.padQ 0) (rootDart s)
    (padExp 0) (j.val + 1)) (Fintype.equivFin (NState V d) (rootDart s)) ?_ (σ j).2
  intro i k
  unfold Seeds.famF Seeds.fam
  rw [if_pos hj]
  simp [padExp, Seeds.kprod_one, padQ, ← Equiv.eq_symm_apply]

/-- At the horizon no record can carry positive live mass. -/
theorem seedMu_horizon_zero {s : HState V d} (hs : P.Good s) {H : ℕ}
    (hH : s.S.card ≤ H) (ω : P.SRecAll s H) : P.seedMu s H H ω = 0 := by
  unfold seedMu
  split_ifs with h
  · have hc : s.S.card ≤ (ω.1 : ℕ) := by omega
    have hl : P.liveS s ω.1 ω.2.1 = false := by
      unfold liveS
      rw [P.histOf_eq_none hs _ hc]
      rfl
    simp [recLaw, hl]
  · rfl

theorem seedMu_zero_mass (s : HState V d) (hd : 1 ≤ d) (H : ℕ) :
    ∑ ω, P.seedMu s H 0 ω = 1 := by
  have he := P.sum_seedMu_slice s (⟨0, by omega⟩ : Fin (H + 1)) (fun _ => (1 : ℝ))
  simp only [mul_one] at he
  refine he.trans (Eq.trans ?_ (P.sum_wS s 0))
  refine Finset.sum_congr rfl fun σ _ => ?_
  change (∑ ν : Fin d → P.Sd s (0 + 1), P.wS s 0 σ * 1 *
    ∏ k, P.kap s 0 σ k (ν k)) = P.wS s 0 σ
  rw [← Finset.mul_sum, P.sum_prod_kap s hd 0 σ, mul_one, mul_one]

lemma seedMu_zero_const (s : HState V d) (hd : 1 ≤ d) {H : ℕ}
    (f : P.SRecAll s H → ℝ) (c : ℝ)
    (hf : ∀ (σ : P.Sd s 0) (ν : Fin d → P.Sd s 1), f ⟨0, (σ, ν)⟩ = c) :
    ∑ ω, P.seedMu s H 0 ω * f ω = c := by
  have he : ∑ ω, P.seedMu s H 0 ω * c = c := by
    rw [← Finset.sum_mul, P.seedMu_zero_mass s hd H, one_mul]
  refine (P.sum_seedMu_slice s (0 : Fin (H + 1)) f).trans (Eq.trans ?_
    ((P.sum_seedMu_slice s (0 : Fin (H + 1)) (fun _ => c)).symm.trans he))
  refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun ν _ => ?_
  exact congrArg (fun z : ℝ => P.recLaw s (H := H) ⟨0, (σ, ν)⟩ * z) (hf σ ν)

/-- Conditional root guarantee for *seed* records; no test invariance required. -/
theorem seedRootError {ι : Type*} [Fintype ι] (hd : 2 ≤ d) {s : HState V d} (hs : P.Good s)
    {H : ℕ} (hH : s.S.card ≤ H) (R : RegressionRun d (P.SRecAll s H) ι)
    (hRH : R.H = H) (hμ : R.μ = P.seedMu s H) (hδ : 0 ≤ R.δr)
    {δF : ℝ} (hF : wnorm (R.μ 0) (fun ω => R.pF 0 ω - P.Yseed G s (lamC d) H ω) ≤ δF) :
    |(∑ ω, R.μ 0 ω * R.phat 0 ω) - hcAngle G (lamC d) s.S s.x| ≤ H * R.eta + δF := by
  have h := R.err_root_of_dead hd hδ (by
    rw [hμ, hRH]
    exact P.seedMu_horizon_zero hs hH)
  rw [hRH] at h
  have hm : ∑ ω, R.μ 0 ω = 1 := by
    rw [hμ]
    exact P.seedMu_zero_mass s (by omega) H
  have he : ∑ ω, R.μ 0 ω * P.Yseed G s (lamC d) H ω = hcAngle G (lamC d) s.S s.x := by
    rw [hμ]
    exact P.seedMu_zero_const s (by omega) (P.Yseed G s (lamC d) H) _ (fun _ _ => rfl)
  have hroot := abs_weighted_mean_le_wnorm (R.μ_nonneg 0) hm
    (fun ω => R.phat 0 ω - P.Yseed G s (lamC d) H ω)
  simp only [mul_sub, Finset.sum_sub_distrib, he] at hroot
  exact hroot.trans ((wnorm_sub_le (R.μ_nonneg 0) (R.phat 0) (R.pF 0)
    (P.Yseed G s (lamC d) H)).trans (add_le_add h hF))

/-- A single chosen record; its calendar need not have positive probability. -/
def seedRootRecord (s : HState V d) (H : ℕ) : P.SRecAll s H :=
  ⟨0, (P.defaultSeed s 0, fun _ => P.defaultSeed s 1)⟩

/-- One evaluation suffices for current-only seed tests. -/
theorem seedRootEvalError {ι : Type*} [Fintype ι] (hd : 2 ≤ d) {s : HState V d} (hs : P.Good s)
    {H : ℕ} (hH : s.S.card ≤ H) (R : RegressionRun d (P.SRecAll s H) ι)
    (hRH : R.H = H) (hμ : R.μ = P.seedMu s H) (hδ : 0 ≤ R.δr)
    {δF : ℝ} (hF : wnorm (R.μ 0) (fun ω => R.pF 0 ω - P.Yseed G s (lamC d) H ω) ≤ δF)
    (hφ : ∀ a (σ : P.Sd s 0) (ν ν' : Fin d → P.Sd s 1),
      R.φ 0 a ⟨0, (σ, ν)⟩ = R.φ 0 a ⟨0, (σ, ν')⟩) :
    |R.phat 0 (P.seedRootRecord s H) - hcAngle G (lamC d) s.S s.x| ≤ H * R.eta + δF := by
  have h := P.seedRootError hd hs hH R hRH hμ hδ hF
  have he : ∑ ω, R.μ 0 ω * R.phat 0 ω = R.phat 0 (P.seedRootRecord s H) := by
    rw [hμ]
    refine P.seedMu_zero_const s (by omega) (R.phat 0) _ ?_
    intro σ ν
    rw [P.seed_eq_default_zero s σ]
    unfold RegressionRun.phat fit seedRootRecord
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hφ a (P.defaultSeed s 0) ν (fun _ => P.defaultSeed s 1)]
  rwa [he] at h

end PortNumbering


end CriticalCounting
