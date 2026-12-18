import CriticalCounting.Walks.Prop31.Anova.Selector

/-!
# The selector coupling: mass of order `a` goes to selector degree `Bin(a, 1/2)`

Paper (§4, "Restoring legality"): *"Tensoring shows that after averaging the pairs, squared mass
of order `a` goes to selector degree `Bin(a,1/2)` without cross terms. At least half the mass of
orders above `r` reaches degree at least `⌊r/2⌋`."*

For `f` on the product space and a pair `(ω₀, ω₁)` of independent draws put
`F_{ω₀ω₁}(b) = f(sel b ω₀ ω₁)` on fair bits `b`.

Main results.
* `E2_nsq_fair_anova`: `E_{ω₀ω₁} ‖(F_{ω₀ω₁})_S‖² = ∑_{A ⊇ S} 2^{-|A|} ‖f_A‖²` (bit component `S`).
* `E2_mass_fair`: the expected bit mass at degree exactly `k` is
  `∑_A binom(|A|,k) 2^{-|A|} ‖f_A‖²` (mass of order `a` goes to degree `Bin(a,1/2)`).
* `E2_tail_fair`: `E_{ω₀ω₁} tail_k(F_{ω₀ω₁}) = ∑_A 2^{-|A|} #{S ⊆ A : |S| > k} ‖f_A‖²`
  (i.e. `∑_A ‖f_A‖² P(Bin(|A|,1/2) > k)`).
* `two_pow_le_two_mul_card`: `2^{|A|} ≤ 2 #{S ⊆ A : |S| > ⌊r/2⌋}` when `|A| > r`.
* `tail_le_two_E2_tail_fair`: `tail_r(f) ≤ 2 E_{ω₀ω₁} tail_{⌊r/2⌋}(F_{ω₀ω₁})`.

The paper's "degree at least `⌊r/2⌋`" is used here in the form "degree `> ⌊r/2⌋`", which holds
for `|A| ≥ r + 1` (slightly stronger; no deviation in substance).
-/

namespace CriticalCounting.Walks.Prop31.Anova

open Finset Function

set_option linter.unusedSectionVars false

universe u v u' v'

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {Ω : ι → Type v} [∀ i, Fintype (Ω i)]

local notation "cj" => starRingEnd ℂ

namespace PW

variable (P : PW Ω)

lemma E2_E {M : Type*} [AddCommGroup M] [Module ℝ M] {ι' : Type u'} [Fintype ι']
    [DecidableEq ι'] {Ω' : ι' → Type v'} [∀ i, Fintype (Ω' i)] (Q : PW Ω')
    (F : (∀ i, Ω' i) → (∀ i, Ω i) → (∀ i, Ω i) → M) :
    P.E2 (fun ω₀ ω₁ => Q.E (fun y => F y ω₀ ω₁)) = Q.E (fun y => P.E2 (F y)) := by
  unfold E2
  simp only [P.E_comm Q]

lemma E_const_mul (c : ℂ) (F : (∀ i, Ω i) → ℂ) : P.E (fun x => c * F x) = c * P.E F := by
  simp only [E, mul_sum, mul_smul_comm]

lemma E_mul_conj_E {ι' : Type u'} [Fintype ι'] [DecidableEq ι'] {Ω' : ι' → Type v'}
    [∀ i, Fintype (Ω' i)] (Q : PW Ω') (F : (∀ i, Ω i) → ℂ) (G : (∀ i, Ω' i) → ℂ) :
    P.E F * cj (Q.E G) = P.E (fun x => Q.E (fun y => F x * cj (G y))) := by
  rw [Q.conj_E, ← P.E_mul_const]
  congr 1
  funext x
  rw [← Q.E_const_mul]

lemma E2_mono {F G : (∀ i, Ω i) → (∀ i, Ω i) → ℝ} (h : ∀ ω₀ ω₁, F ω₀ ω₁ ≤ G ω₀ ω₁) :
    P.E2 F ≤ P.E2 G :=
  P.E_mono fun ω₀ => P.E_mono fun ω₁ => h ω₀ ω₁

lemma E2_const {M : Type*} [AddCommGroup M] [Module ℝ M] (c : M) :
    P.E2 (fun _ _ => c) = c := by
  simp only [E2, E_const]

/-- The bit components of `b ↦ f(sel b ω₀ ω₁)`. -/
lemma fair_anova_sel_sum (S : Finset ι) (f : (∀ i, Ω i) → ℂ) (ω₀ ω₁ : ∀ i, Ω i) :
    (fair ι).anova S (fun b => f (sel b ω₀ ω₁)) = fun b =>
      ∑ A ∈ univ.filter (fun A => S ⊆ A),
        (fair ι).E (fun c => chi S c b * P.anova A f (sel c ω₀ ω₁)) := by
  have : (fun b : ι → Bool => f (sel b ω₀ ω₁)) =
      fun b => ∑ A, P.anova A f (sel b ω₀ ω₁) := by
    funext b; rw [P.sum_anova]
  rw [this, (fair ι).anova_sum]
  funext b
  rw [← sum_filter_add_sum_filter_not univ (fun A => S ⊆ A)]
  rw [sum_eq_zero (s := univ.filter (fun A => ¬ S ⊆ A)) (fun A hA => by
    simp only [mem_filter, mem_univ, true_and] at hA
    rw [fair_anova_sel (P.depOn_anova A f), if_neg hA]), add_zero]
  refine sum_congr rfl fun A hA => ?_
  simp only [mem_filter, mem_univ, true_and] at hA
  rw [fair_anova_sel (P.depOn_anova A f), if_pos hA]

/-- Cross terms of two bit components. -/
lemma E2_ip_K (S A A' : Finset ι) (hSA : S ⊆ A) (f : (∀ i, Ω i) → ℂ) :
    P.E2 (fun ω₀ ω₁ => (fair ι).ip
      (fun b => (fair ι).E (fun c => chi S c b * P.anova A f (sel c ω₀ ω₁)))
      (fun b => (fair ι).E (fun c => chi S c b * P.anova A' f (sel c ω₀ ω₁)))) =
      if A = A' then (1 / 2 : ℂ) ^ A.card * ((P.nsq (P.anova A f) : ℝ) : ℂ) else 0 := by
  have h1 : ∀ ω₀ ω₁, (fair ι).ip
      (fun b => (fair ι).E (fun c => chi S c b * P.anova A f (sel c ω₀ ω₁)))
      (fun b => (fair ι).E (fun c => chi S c b * P.anova A' f (sel c ω₀ ω₁))) =
      (fair ι).E (fun b => (fair ι).E (fun c => (fair ι).E (fun c' => chi S c b * chi S c' b *
        (P.anova A f (sel c ω₀ ω₁) * cj (P.anova A' f (sel c' ω₀ ω₁)))))) := by
    intro ω₀ ω₁
    unfold PW.ip
    congr 1
    funext b
    rw [(fair ι).E_mul_conj_E (fair ι)]
    congr 1; funext c; congr 1; funext c'
    rw [map_mul, conj_chi]
    ring
  simp only [h1]
  rw [P.E2_E (fair ι)]
  simp only [P.E2_E (fair ι), P.E2_const_mul, P.E2_anova]
  have h2 : ∀ b c c' : ι → Bool, chi S c b * chi S c' b *
      (if A = A' ∧ ∀ j ∈ A, c j = c' j then P.ip (P.anova A f) (P.anova A' f) else 0) =
      if A = A' then
        (if ∀ j ∈ A, c' j = c j then (1 : ℂ) else 0) * P.ip (P.anova A f) (P.anova A' f)
      else 0 := by
    intro b c c'
    by_cases hAA : A = A'
    · rw [if_pos hAA]
      by_cases h : ∀ j ∈ A, c j = c' j
      · have h' : ∀ j ∈ A, c' j = c j := fun j hj => (h j hj).symm
        rw [if_pos ⟨hAA, h⟩, if_pos h', chi_congr_left (fun j hj => h' j (hSA hj)) b,
          chi_mul_self, one_mul]
      · have h' : ¬ ∀ j ∈ A, c' j = c j := fun h' => h fun j hj => (h' j hj).symm
        rw [if_neg (fun h'' => h h''.2), if_neg h']
        ring
    · rw [if_neg (fun h => hAA h.1), if_neg hAA, mul_zero]
  simp only [h2]
  by_cases hAA : A = A'
  · subst hAA
    simp only [if_true, (fair ι).E_mul_const, fair_E_agree, (fair ι).E_const, ofReal_nsq]
  · simp only [hAA, if_false, (fair ι).E_zero]

/-- `E_{ω₀ω₁} ‖(F_{ω₀ω₁})_S‖² = ∑_{A ⊇ S} 2^{-|A|} ‖f_A‖²`. -/
theorem E2_nsq_fair_anova (S : Finset ι) (f : (∀ i, Ω i) → ℂ) :
    P.E2 (fun ω₀ ω₁ => (fair ι).nsq ((fair ι).anova S (fun b => f (sel b ω₀ ω₁)))) =
      ∑ A ∈ univ.filter (fun A => S ⊆ A), (1 / 2 : ℝ) ^ A.card * P.nsq (P.anova A f) := by
  set 𝒜 := univ.filter (fun A : Finset ι => S ⊆ A) with h𝒜
  set K : Finset ι → (∀ i, Ω i) → (∀ i, Ω i) → (ι → Bool) → ℂ :=
    fun A ω₀ ω₁ b => (fair ι).E (fun c => chi S c b * P.anova A f (sel c ω₀ ω₁)) with hK
  apply Complex.ofReal_injective
  rw [P.ofReal_E2]
  have h : ∀ ω₀ ω₁, ((((fair ι).nsq ((fair ι).anova S (fun b => f (sel b ω₀ ω₁)))) : ℝ) : ℂ) =
      ∑ A ∈ 𝒜, ∑ A' ∈ 𝒜, (fair ι).ip (K A ω₀ ω₁) (K A' ω₀ ω₁) := by
    intro ω₀ ω₁
    rw [(fair ι).ofReal_nsq, P.fair_anova_sel_sum]
    exact (fair ι).ip_sum_sum 𝒜 𝒜 (fun A => K A ω₀ ω₁) (fun A => K A ω₀ ω₁)
  simp only [h, P.E2_sum]
  have h2 : ∀ A ∈ 𝒜, ∑ A' ∈ 𝒜, P.E2 (fun ω₀ ω₁ => (fair ι).ip (K A ω₀ ω₁) (K A' ω₀ ω₁)) =
      (1 / 2 : ℂ) ^ A.card * ((P.nsq (P.anova A f) : ℝ) : ℂ) := by
    intro A hA
    have hSA : S ⊆ A := by simpa [h𝒜] using hA
    rw [sum_congr rfl fun A' _ => P.E2_ip_K S A A' hSA f, sum_ite_eq 𝒜 A]
    simp [hA]
  rw [sum_congr rfl h2]
  push_cast
  rfl

/-- `E_{ω₀ω₁} tail_k(F_{ω₀ω₁}) = ∑_A 2^{-|A|} #{S ⊆ A : |S| > k} ‖f_A‖²`. -/
theorem E2_tail_fair (k : ℕ) (f : (∀ i, Ω i) → ℂ) :
    P.E2 (fun ω₀ ω₁ => (fair ι).tail k (fun b => f (sel b ω₀ ω₁))) =
      ∑ A, (1 / 2 : ℝ) ^ A.card * ((A.powerset.filter (fun S => k < S.card)).card : ℝ) *
        P.nsq (P.anova A f) := by
  unfold PW.tail
  rw [P.E2_sum]
  simp only [P.E2_nsq_fair_anova]
  rw [sum_comm' (t' := univ) (s' := fun A => A.powerset.filter (fun S => k < S.card)) (by
    intro S A
    simp only [mem_filter, mem_univ, true_and, mem_powerset]
    tauto)]
  refine sum_congr rfl fun A _ => ?_
  rw [sum_const, nsmul_eq_mul]
  ring

/-- Selector degree is binomial: the expected bit mass at degree exactly `k` is
`∑_A ‖f_A‖² binom(|A|,k) 2^{-|A|} = ∑_A ‖f_A‖² P(Bin(|A|,1/2) = k)`. -/
theorem E2_mass_fair (k : ℕ) (f : (∀ i, Ω i) → ℂ) :
    P.E2 (fun ω₀ ω₁ => ∑ S ∈ univ.filter (fun S : Finset ι => S.card = k),
        (fair ι).nsq ((fair ι).anova S (fun b => f (sel b ω₀ ω₁)))) =
      ∑ A, ((A.card.choose k : ℕ) : ℝ) * (1 / 2 : ℝ) ^ A.card * P.nsq (P.anova A f) := by
  rw [P.E2_sum]
  simp only [P.E2_nsq_fair_anova]
  rw [sum_comm' (t' := univ) (s' := fun A => powersetCard k A) (by
    intro S A
    simp only [mem_filter, mem_univ, true_and, mem_powersetCard]
    tauto)]
  refine sum_congr rfl fun A _ => ?_
  rw [sum_const, card_powersetCard, nsmul_eq_mul]
  ring

end PW

/-- If `|A| > r` then at least half of the subsets of `A` have more than `⌊r/2⌋` elements. -/
lemma two_pow_le_two_mul_card {A : Finset ι} {r : ℕ} (h : r < A.card) :
    2 ^ A.card ≤ 2 * (A.powerset.filter (fun S => r / 2 < S.card)).card := by
  set L := A.powerset.filter (fun S => r / 2 < S.card)
  set Sm := A.powerset.filter (fun S => ¬ r / 2 < S.card)
  have hsum : L.card + Sm.card = 2 ^ A.card := by
    rw [card_filter_add_card_filter_not, card_powerset]
  have hle : Sm.card ≤ L.card := by
    refine card_le_card_of_injOn (fun S => A \ S) ?_ ?_
    · intro S hS
      simp only [Sm, coe_filter, Set.mem_ofPred_eq, mem_powerset] at hS
      simp only [L, coe_filter, Set.mem_ofPred_eq, mem_powerset]
      refine ⟨sdiff_subset, ?_⟩
      rw [card_sdiff_of_subset hS.1]
      omega
    · intro S hS S' hS' hSS
      simp only [Sm, coe_filter, Set.mem_ofPred_eq, mem_powerset] at hS hS'
      have hSS' : A \ S = A \ S' := hSS
      calc S = A \ (A \ S) := (Finset.sdiff_sdiff_eq_self hS.1).symm
        _ = A \ (A \ S') := by rw [hSS']
        _ = S' := Finset.sdiff_sdiff_eq_self hS'.1
  omega

namespace PW

variable (P : PW Ω)

/-- At least half the mass above order `r` reaches selector degree above `⌊r/2⌋`:
`tail_r(f) ≤ 2 E_{ω₀ω₁} tail_{⌊r/2⌋}(F_{ω₀ω₁})`. -/
theorem tail_le_two_E2_tail_fair (r : ℕ) (f : (∀ i, Ω i) → ℂ) :
    P.tail r f ≤ 2 * P.E2 (fun ω₀ ω₁ => (fair ι).tail (r / 2) (fun b => f (sel b ω₀ ω₁))) := by
  rw [P.E2_tail_fair, mul_sum]
  unfold PW.tail
  calc ∑ A ∈ univ.filter (fun A : Finset ι => r < A.card), P.nsq (P.anova A f)
      ≤ ∑ A ∈ univ.filter (fun A : Finset ι => r < A.card), 2 * ((1 / 2 : ℝ) ^ A.card *
          ((A.powerset.filter (fun S => r / 2 < S.card)).card : ℝ) * P.nsq (P.anova A f)) := by
        refine sum_le_sum fun A hA => ?_
        simp only [mem_filter, mem_univ, true_and] at hA
        have hc := two_pow_le_two_mul_card hA
        have hc' : (2 : ℝ) ^ A.card ≤ 2 * ((A.powerset.filter (fun S => r / 2 < S.card)).card) := by
          exact_mod_cast hc
        have hn := P.nsq_nonneg (P.anova A f)
        have h1 : (1 : ℝ) ≤ 2 * ((1 / 2 : ℝ) ^ A.card *
            ((A.powerset.filter (fun S => r / 2 < S.card)).card : ℝ)) := by
          have h2 : (0 : ℝ) < 2 ^ A.card := by positivity
          have h3 : (2 : ℝ) * ((1 / 2 : ℝ) ^ A.card *
              ((A.powerset.filter (fun S => r / 2 < S.card)).card : ℝ)) =
              (2 * ((A.powerset.filter (fun S => r / 2 < S.card)).card : ℝ)) / 2 ^ A.card := by
            rw [one_div_pow]; field_simp
          rw [h3, le_div_iff₀ h2]
          linarith
        nlinarith
    _ ≤ ∑ A, 2 * ((1 / 2 : ℝ) ^ A.card *
          ((A.powerset.filter (fun S => r / 2 < S.card)).card : ℝ) * P.nsq (P.anova A f)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun A _ _ =>
          mul_nonneg (by norm_num) (mul_nonneg (by positivity) (P.nsq_nonneg _))

end PW

end CriticalCounting.Walks.Prop31.Anova
