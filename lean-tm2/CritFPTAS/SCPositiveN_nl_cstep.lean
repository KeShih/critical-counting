import CritFPTAS.SCPositiveSplit

/-!
# SC-POSITIVE node `[NL-CSTEP]` (sorry-free)

Design report: `formalization/reports/SCPOSITIVE-design.md` §14. Proves
`nl_cstep_proof : PosNLCStepStmt` (statement: `SCPositiveSplit.lean:266`).
Source (positive.md §5): "By the entropy chain rule for the random reveal order": one step of the
chain rule. Revealing one more site `x ∈ J` splits the expected conditional relative entropy on `J`
into the conditional Bernoulli relative entropy at `x` and the expected conditional relative entropy
on `J − x`. Generic in two nonnegative (unnormalized) laws with `μ ≪ ν`.

Proof (finite sums only; no fiber enumeration is needed). Write `M_J(σ) = Σ_{ω ∈ fiberOff J σ} μ ω`
(`mass`), and `N_J` for `ν`.

1. (`condKLE_eq_sum`) `condKLE μ ν J = Σ_σ μ σ · log((μσ/M_J σ)/(νσ/N_J σ))`. The double sum over
   pairs in a common fiber is symmetric (`sum_fiber_swap`), the masses are fiber invariant
   (`mass_congr`), and `M_J(σ) = 0` forces `μ σ = 0` (`sum_mul_sum_fiber_div`).
2. (`sum_bernKL`) `Σ_σ μσ · bernKL(p_σ, q_σ) = Σ_σ μσ · (σ_x ? log(p/q) : log((1−p)/(1−q)))` with
   `p = condOcc μ J x σ`, `q = condOcc ν J x σ`: the tower property `Σ μσ p_σ h_σ = Σ μσ 1{σ_x} h_σ`
   for fiber-invariant `h` (`tower`).
3. (`log_split`) For `μσ > 0` (so `νσ > 0` by `μ ≪ ν`, and all four masses are positive):
   `σ_x ? p : 1 − p = M_{J−x}(σ)/M_J(σ)` (`condOcc_side`, from
   `(fiberOff J σ).filter (· x = σ x) = fiberOff (J.erase x) σ`, `fiberOff_erase`), the same for `ν`,
   and `log((a/M)/(b/N)) = log((M'/M)/(N'/N)) + log((a/M')/(b/N'))` (`Real.log_mul`).

The hypothesis `x ∈ J` of the frozen statement is not used (for `x ∉ J` both sides agree too).

Reused: Mathlib `Finset.sum_filter`, `Finset.sum_comm`, `Finset.filter_filter`, `Finset.filter_congr`,
`Finset.sum_filter_add_sum_filter_not`, `Finset.single_le_sum`, `Finset.mul_sum`, `Finset.sum_mul`,
`Finset.sum_div`, `Real.log_mul`. Negative search: Mathlib's `InformationTheory.klDiv_compProd_eq_add`
(`InformationTheory/KullbackLeibler/ChainRule.lean`) is the measure/kernel chain rule; bridging the
unnormalized finite `condKLE` to `klDiv` of `Measure.compProd` would cost more than this direct
proof. No finite chain rule in CritFPTAS or CriticalCounting.
-/

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace CritFPTAS.SCPositive

open Finset

namespace NLCStep

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The mass of the fiber of `σ` off `J`: `Σ_{ω ∈ fiberOff J σ} μ ω`. -/
def mass (μ : (V → Bool) → ℝ) (J : Finset V) (σ : V → Bool) : ℝ := ∑ ω ∈ fiberOff J σ, μ ω

lemma mem_fiberOff {J : Finset V} {σ ω : V → Bool} :
    ω ∈ fiberOff J σ ↔ ∀ y, y ∉ J → ω y = σ y := by
  simp [fiberOff]

lemma self_mem_fiberOff (J : Finset V) (σ : V → Bool) : σ ∈ fiberOff J σ :=
  mem_fiberOff.2 (fun _ _ => rfl)

lemma fiberOff_eq_of_mem {J : Finset V} {σ σ' : V → Bool} (h : σ' ∈ fiberOff J σ) :
    fiberOff J σ' = fiberOff J σ := by
  rw [mem_fiberOff] at h
  ext ω
  rw [mem_fiberOff, mem_fiberOff]
  constructor
  · intro hω y hy; rw [hω y hy, h y hy]
  · intro hω y hy; rw [hω y hy, h y hy]

lemma mass_congr (μ : (V → Bool) → ℝ) {J : Finset V} {σ σ' : V → Bool}
    (h : σ' ∈ fiberOff J σ) : mass μ J σ' = mass μ J σ := by
  unfold mass; rw [fiberOff_eq_of_mem h]

lemma le_mass {μ : (V → Bool) → ℝ} (hμ : ∀ σ, 0 ≤ μ σ) (J : Finset V) (σ : V → Bool) :
    μ σ ≤ mass μ J σ :=
  single_le_sum (fun ω _ => hμ ω) (self_mem_fiberOff J σ)

lemma eq_zero_of_mass_eq_zero {μ : (V → Bool) → ℝ} (hμ : ∀ σ, 0 ≤ μ σ) {J : Finset V}
    {σ : V → Bool} (h : mass μ J σ = 0) : μ σ = 0 :=
  le_antisymm (h ▸ le_mass hμ J σ) (hμ σ)

/-- The double sum over pairs in a common fiber is symmetric. -/
lemma sum_fiber_swap (J : Finset V) (f : (V → Bool) → (V → Bool) → ℝ) :
    ∑ σ, ∑ σ' ∈ fiberOff J σ, f σ σ' = ∑ σ', ∑ σ ∈ fiberOff J σ', f σ σ' := by
  unfold fiberOff
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl (fun a _ => sum_congr rfl (fun b _ => ?_))
  exact if_congr ⟨fun h z hz => (h z hz).symm, fun h z hz => (h z hz).symm⟩ rfl rfl

/-- Averaging over fibers: `Σ_σ μσ Σ_{σ' ~ σ} g σ' = Σ_σ' M(σ') g σ'`. -/
lemma sum_mul_sum_fiber (μ g : (V → Bool) → ℝ) (J : Finset V) :
    ∑ σ, μ σ * ∑ σ' ∈ fiberOff J σ, g σ' = ∑ σ', mass μ J σ' * g σ' := by
  simp_rw [mul_sum]
  rw [sum_fiber_swap J (fun σ σ' => μ σ * g σ')]
  refine sum_congr rfl (fun σ' _ => ?_)
  unfold mass; rw [sum_mul]

/-- Averaging over fibers with the normalisation: if `φ` vanishes where `μ` does,
`Σ_σ μσ Σ_{σ' ~ σ} φ σ' / M(σ') = Σ_σ φ σ`. -/
lemma sum_mul_sum_fiber_div {μ : (V → Bool) → ℝ} (hμ : ∀ σ, 0 ≤ μ σ) (J : Finset V)
    (φ : (V → Bool) → ℝ) (hφ : ∀ σ, μ σ = 0 → φ σ = 0) :
    ∑ σ, μ σ * ∑ σ' ∈ fiberOff J σ, φ σ' / mass μ J σ' = ∑ σ, φ σ := by
  rw [sum_mul_sum_fiber]
  refine sum_congr rfl (fun σ _ => ?_)
  by_cases hM : mass μ J σ = 0
  · rw [hM, hφ σ (eq_zero_of_mass_eq_zero hμ hM)]; simp
  · field_simp

/-- **Step 1.** `condKLE μ ν J = Σ_σ μσ log((μσ/M_J σ)/(νσ/N_J σ))`. -/
lemma condKLE_eq_sum {μ : (V → Bool) → ℝ} (ν : (V → Bool) → ℝ) (hμ : ∀ σ, 0 ≤ μ σ)
    (J : Finset V) :
    condKLE μ ν J = ∑ σ, μ σ * Real.log ((μ σ / mass μ J σ) / (ν σ / mass ν J σ)) := by
  unfold condKLE condKL
  have h1 : ∀ σ, ∑ σ' ∈ fiberOff J σ, (μ σ' / ∑ ω ∈ fiberOff J σ, μ ω) *
      Real.log ((μ σ' / ∑ ω ∈ fiberOff J σ, μ ω) / (ν σ' / ∑ ω ∈ fiberOff J σ, ν ω)) =
      ∑ σ' ∈ fiberOff J σ, (μ σ' * Real.log ((μ σ' / mass μ J σ') / (ν σ' / mass ν J σ'))) /
        mass μ J σ' := by
    intro σ
    refine sum_congr rfl (fun σ' hσ' => ?_)
    rw [mass_congr μ hσ', mass_congr ν hσ']
    unfold mass
    ring
  refine (sum_congr rfl (fun σ _ => by rw [h1 σ])).trans ?_
  exact sum_mul_sum_fiber_div hμ J _ (fun σ h => by rw [h, zero_mul])

/-- `condOcc` as a fiber sum. -/
lemma condOcc_eq (ν : (V → Bool) → ℝ) (J : Finset V) (x : V) (σ : V → Bool) :
    condOcc ν J x σ = (∑ ω ∈ fiberOff J σ, if ω x = true then ν ω else 0) / mass ν J σ := by
  unfold condOcc mass fiberOff
  rw [← sum_filter, filter_filter]

lemma condOcc_congr (ν : (V → Bool) → ℝ) (J : Finset V) (x : V) {σ σ' : V → Bool}
    (h : σ' ∈ fiberOff J σ) : condOcc ν J x σ' = condOcc ν J x σ := by
  rw [condOcc_eq, condOcc_eq, mass_congr ν h, fiberOff_eq_of_mem h]

/-- The tower property for the occupancy at `x`: for `h` constant on the fibers off `J`,
`Σ_σ μσ (condOcc μ J x σ · h σ) = Σ_σ μσ 1{σ_x} h σ`. -/
lemma tower {μ : (V → Bool) → ℝ} (hμ : ∀ σ, 0 ≤ μ σ) (J : Finset V) (x : V)
    (h : (V → Bool) → ℝ) (hh : ∀ σ σ', σ' ∈ fiberOff J σ → h σ' = h σ) :
    ∑ σ, μ σ * (condOcc μ J x σ * h σ) = ∑ σ, μ σ * (if σ x = true then h σ else 0) := by
  have h1 : ∀ σ, condOcc μ J x σ * h σ =
      ∑ σ' ∈ fiberOff J σ, (if σ' x = true then μ σ' * h σ' else 0) / mass μ J σ' := by
    intro σ
    rw [condOcc_eq, div_mul_eq_mul_div, sum_mul, sum_div]
    refine sum_congr rfl (fun σ' hσ' => ?_)
    rw [mass_congr μ hσ', hh σ σ' hσ']
    split_ifs <;> simp
  refine (sum_congr rfl (fun σ _ => by rw [h1 σ])).trans ?_
  rw [sum_mul_sum_fiber_div hμ J _ (fun σ h0 => by simp [h0])]
  refine sum_congr rfl (fun σ _ => ?_)
  split_ifs <;> simp

/-- **Step 2**, generic form: for fiber-invariant `L1, L0`,
`Σ μσ (p L1 + (1 − p) L0) = Σ μσ (σ_x ? L1 : L0)`. -/
lemma sum_bern_gen {μ : (V → Bool) → ℝ} (hμ : ∀ σ, 0 ≤ μ σ) (J : Finset V) (x : V)
    (L1 L0 : (V → Bool) → ℝ) (h1 : ∀ σ σ', σ' ∈ fiberOff J σ → L1 σ' = L1 σ)
    (h0 : ∀ σ σ', σ' ∈ fiberOff J σ → L0 σ' = L0 σ) :
    ∑ σ, μ σ * (condOcc μ J x σ * L1 σ + (1 - condOcc μ J x σ) * L0 σ) =
      ∑ σ, μ σ * (if σ x = true then L1 σ else L0 σ) := by
  have t1 := tower hμ J x L1 h1
  have t0 := tower hμ J x L0 h0
  calc ∑ σ, μ σ * (condOcc μ J x σ * L1 σ + (1 - condOcc μ J x σ) * L0 σ)
      = ∑ σ, μ σ * (condOcc μ J x σ * L1 σ) +
          (∑ σ, μ σ * L0 σ - ∑ σ, μ σ * (condOcc μ J x σ * L0 σ)) := by
        rw [← sum_sub_distrib, ← sum_add_distrib]
        refine sum_congr rfl (fun σ _ => ?_)
        ring
    _ = ∑ σ, μ σ * (if σ x = true then L1 σ else 0) +
          (∑ σ, μ σ * L0 σ - ∑ σ, μ σ * (if σ x = true then L0 σ else 0)) := by
        rw [t1, t0]
    _ = ∑ σ, μ σ * (if σ x = true then L1 σ else L0 σ) := by
        rw [← sum_sub_distrib, ← sum_add_distrib]
        refine sum_congr rfl (fun σ _ => ?_)
        split_ifs <;> ring

/-- **Step 2.** The expected conditional Bernoulli relative entropy at `x`. -/
lemma sum_bernKL {μ : (V → Bool) → ℝ} (ν : (V → Bool) → ℝ) (hμ : ∀ σ, 0 ≤ μ σ)
    (J : Finset V) (x : V) :
    ∑ σ, μ σ * bernKL (condOcc μ J x σ) (condOcc ν J x σ) =
      ∑ σ, μ σ * (if σ x = true then Real.log (condOcc μ J x σ / condOcc ν J x σ)
        else Real.log ((1 - condOcc μ J x σ) / (1 - condOcc ν J x σ))) :=
  sum_bern_gen hμ J x (fun σ => Real.log (condOcc μ J x σ / condOcc ν J x σ))
    (fun σ => Real.log ((1 - condOcc μ J x σ) / (1 - condOcc ν J x σ)))
    (fun σ σ' h => by simp only [condOcc_congr μ J x h, condOcc_congr ν J x h])
    (fun σ σ' h => by simp only [condOcc_congr μ J x h, condOcc_congr ν J x h])

/-- Revealing `x`: the part of the fiber off `J` that agrees with `σ` at `x` is the fiber off
`J − x`. -/
lemma fiberOff_erase (J : Finset V) (x : V) (σ : V → Bool) :
    (fiberOff J σ).filter (fun ω => ω x = σ x) = fiberOff (J.erase x) σ := by
  ext ω
  rw [mem_filter, mem_fiberOff, mem_fiberOff]
  constructor
  · rintro ⟨h, hx⟩ y hy
    by_cases hyx : y = x
    · subst hyx; exact hx
    · exact h y (fun hyJ => hy (mem_erase.2 ⟨hyx, hyJ⟩))
  · intro h
    exact ⟨fun y hy => h y (fun hyJ => hy (mem_of_mem_erase hyJ)),
      h x (fun hxJ => (ne_of_mem_erase hxJ) rfl)⟩

/-- The conditional probability of the revealed value: `σ_x ? p : 1 − p = M_{J−x}(σ)/M_J(σ)`. -/
lemma condOcc_side (ν : (V → Bool) → ℝ) (J : Finset V) (x : V) (σ : V → Bool)
    (hN : mass ν J σ ≠ 0) :
    (if σ x = true then condOcc ν J x σ else 1 - condOcc ν J x σ) =
      mass ν (J.erase x) σ / mass ν J σ := by
  rw [condOcc_eq]
  unfold mass at hN ⊢
  rw [← fiberOff_erase J x σ, ← sum_filter]
  by_cases hx : σ x = true
  · rw [if_pos hx]
    have hf : (fiberOff J σ).filter (fun ω => ω x = σ x) =
        (fiberOff J σ).filter (fun ω => ω x = true) :=
      filter_congr (fun ω _ => by rw [hx])
    rw [hf]
  · rw [if_neg hx]
    have hx' : σ x = false := by simpa using hx
    have hf : (fiberOff J σ).filter (fun ω => ω x = σ x) =
        (fiberOff J σ).filter (fun ω => ¬ ω x = true) :=
      filter_congr (fun ω _ => by rw [hx']; simp)
    have hsplit := sum_filter_add_sum_filter_not (fiberOff J σ) (fun ω => ω x = true) ν
    rw [hf, show (∑ ω ∈ (fiberOff J σ).filter (fun ω => ¬ ω x = true), ν ω) =
        (∑ ω ∈ fiberOff J σ, ν ω) - ∑ ω ∈ (fiberOff J σ).filter (fun ω => ω x = true), ν ω by
          linarith, sub_div, div_self hN]

/-- **Step 3.** The pointwise splitting of the log-likelihood ratio on the support of `μ`. -/
lemma log_split {μ ν : (V → Bool) → ℝ} (hμ : ∀ σ, 0 ≤ μ σ) (hν : ∀ σ, 0 ≤ ν σ)
    (hac : ∀ σ, ν σ = 0 → μ σ = 0) (J : Finset V) (x : V) (σ : V → Bool) (hσ : μ σ ≠ 0) :
    Real.log ((μ σ / mass μ J σ) / (ν σ / mass ν J σ)) =
      (if σ x = true then Real.log (condOcc μ J x σ / condOcc ν J x σ)
        else Real.log ((1 - condOcc μ J x σ) / (1 - condOcc ν J x σ))) +
      Real.log ((μ σ / mass μ (J.erase x) σ) / (ν σ / mass ν (J.erase x) σ)) := by
  have hμp : 0 < μ σ := lt_of_le_of_ne (hμ σ) (Ne.symm hσ)
  have hνp : 0 < ν σ := lt_of_le_of_ne (hν σ) (fun h => hσ (hac σ h.symm))
  have hM : 0 < mass μ J σ := hμp.trans_le (le_mass hμ J σ)
  have hN : 0 < mass ν J σ := hνp.trans_le (le_mass hν J σ)
  have hM' : 0 < mass μ (J.erase x) σ := hμp.trans_le (le_mass hμ _ σ)
  have hN' : 0 < mass ν (J.erase x) σ := hνp.trans_le (le_mass hν _ σ)
  have e : (if σ x = true then Real.log (condOcc μ J x σ / condOcc ν J x σ)
        else Real.log ((1 - condOcc μ J x σ) / (1 - condOcc ν J x σ))) =
      Real.log ((mass μ (J.erase x) σ / mass μ J σ) / (mass ν (J.erase x) σ / mass ν J σ)) := by
    have hs := condOcc_side μ J x σ hM.ne'
    have ht := condOcc_side ν J x σ hN.ne'
    split_ifs at hs ht ⊢ with hx
    · rw [hs, ht]
    · rw [hs, ht]
  rw [e, ← Real.log_mul (by positivity) (by positivity)]
  congr 1
  field_simp

end NLCStep

open NLCStep in
/-- **[NL-CSTEP]** (positive.md §5: "By the entropy chain rule for the random reveal order"): one
step of the chain rule, for nonnegative unnormalized `μ ≪ ν`. -/
theorem nl_cstep_proof : PosNLCStepStmt := by
  intro V _ _ μ ν hμ hν hac J x hx
  rw [condKLE_eq_sum ν hμ J, condKLE_eq_sum ν hμ (J.erase x), sum_bernKL ν hμ J x,
    ← sum_add_distrib]
  refine sum_congr rfl (fun σ _ => ?_)
  by_cases hσ : μ σ = 0
  · simp [hσ]
  · rw [log_split hμ hν hac J x σ hσ]; ring

end CritFPTAS.SCPositive
