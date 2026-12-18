import CriticalCounting.Walks.Prop31.Anova.Double
import CriticalCounting.Walks.Prop31.Anova.Order
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Replacement differences: the identity (eq:swaps)

Paper (§4, "Replacing intervals"): *"Let `Δ_Q` take differences replacing the coordinates of `Q`
by independent copies. ...
`2^R ∑_A binom(|A|, R) ‖f_A‖² = ∑_{|Q|=R} E|Δ_Q f|² ≤ 4^R P^R + (C(m+1))^R e^{-L^4}`.
Here `f_A` denotes the orthogonal component centered in the coordinates of `A` and constant in
the rest. Replacement kills constants and doubles the squared norm in each replaced centered
coordinate, proving the equality. ... Taking a sufficiently large polynomial `k` makes the
squared tail above `k` at most `e^{-10L}` since `binom(k, R) ≥ (k/R)^R` for `k ≥ R`."*

This file proves the left equality of (eq:swaps) for every function on a finite product space,
and the tail consequence.  (The right inequality is Lemma 4.1 plus Cauchy–Schwarz, other lanes.)

Definitions.  `swapDiff Q f ω ω' = ∑_{I ⊆ Q} (-1)^{|Q|+|I|} f(ω with the coordinates in `I`
replaced by those of `ω'`)` (the paper's `Δ_Q f`; `(-1)^{|Q|+|I|} = (-1)^{|Q|-|I|}`), on the
doubled space with law `P ⊗ P` (`P.E2`).

Main results.
* `E2_swapDiff`: `E|Δ_Q f|² = 2^{|Q|} ∑_{A ⊇ Q} ‖f_A‖²`.
* `sum_E2_swapDiff` (eq:swaps, left equality):
  `∑_{|Q|=R} E|Δ_Q f|² = 2^R ∑_A binom(|A|,R) ‖f_A‖²`.
* `choose_mul_tail_le`: for `R ≤ k`, `binom(k,R) 2^R tail_k(f) ≤ ∑_{|Q|=R} E|Δ_Q f|²`.
* `pow_le_choose_mul`: `k^R ≤ R^R binom(k,R)` for `R ≤ k`; hence `tail_le_swaps`:
  for `1 ≤ R ≤ k`, `tail_k(f) ≤ (R/k)^R 2^{-R} ∑_{|Q|=R} E|Δ_Q f|²`.

No deviations.
-/

namespace CriticalCounting.Walks.Prop31.Anova

open Finset Function

set_option linter.unusedSectionVars false

universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {Ω : ι → Type v} [∀ i, Fintype (Ω i)]

local notation "cj" => starRingEnd ℂ

/-- The replacement difference `Δ_Q f(ω, ω')`. -/
noncomputable def swapDiff (Q : Finset ι) (f : (∀ i, Ω i) → ℂ) (ω ω' : ∀ i, Ω i) : ℂ :=
  ∑ I ∈ Q.powerset, (-1 : ℂ) ^ (Q.card + I.card) * f (I.piecewise ω' ω)

lemma piecewise_eq_sel (I : Finset ι) (ω ω' : ∀ i, Ω i) :
    I.piecewise ω' ω = sel (fun j => decide (j ∈ I)) ω ω' := by
  funext j; by_cases h : j ∈ I <;> simp [sel, h]

lemma swapDiff_eq_zero_of_indep {Q : Finset ι} {j : ι} (hj : j ∈ Q) {f : (∀ i, Ω i) → ℂ}
    (h : IndepOf j f) (ω ω' : ∀ i, Ω i) : swapDiff Q f ω ω' = 0 := by
  rw [← insert_erase hj]
  unfold swapDiff
  rw [sum_powerset_insert (notMem_erase j Q), ← sum_add_distrib]
  refine sum_eq_zero fun I hI => ?_
  have hjI : j ∉ I := fun h' => notMem_erase j Q (mem_powerset.1 hI h')
  rw [card_insert_of_notMem (notMem_erase j Q), card_insert_of_notMem hjI, piecewise_insert, h]
  ring

lemma swapDiff_sum {κ : Type*} (Q : Finset ι) (s : Finset κ) (F : κ → (∀ i, Ω i) → ℂ)
    (ω ω' : ∀ i, Ω i) :
    swapDiff Q (fun x => ∑ k ∈ s, F k x) ω ω' = ∑ k ∈ s, swapDiff Q (F k) ω ω' := by
  simp only [swapDiff, mul_sum]
  exact sum_comm

namespace PW

variable (P : PW Ω)

lemma swapDiff_eq_sum_anova (Q : Finset ι) (f : (∀ i, Ω i) → ℂ) (ω ω' : ∀ i, Ω i) :
    swapDiff Q f ω ω' =
      ∑ A ∈ univ.filter (fun A => Q ⊆ A), swapDiff Q (P.anova A f) ω ω' := by
  conv_lhs => rw [← P.sum_anova_fun f]
  rw [swapDiff_sum, ← sum_filter_add_sum_filter_not univ (fun A => Q ⊆ A)]
  rw [sum_eq_zero (s := univ.filter (fun A => ¬ Q ⊆ A)) (fun A hA => by
    simp only [mem_filter, mem_univ, true_and] at hA
    obtain ⟨j, hjQ, hjA⟩ := not_subset.1 hA
    exact swapDiff_eq_zero_of_indep hjQ ((P.depOn_anova A f).indepOf hjA) ω ω'), add_zero]

/-- `E|Δ_Q f|² = 2^{|Q|} ∑_{A ⊇ Q} ‖f_A‖²`. -/
theorem E2_swapDiff (Q : Finset ι) (f : (∀ i, Ω i) → ℂ) :
    P.E2 (fun ω ω' => Complex.normSq (swapDiff Q f ω ω')) =
      2 ^ Q.card * ∑ A ∈ univ.filter (fun A => Q ⊆ A), P.nsq (P.anova A f) := by
  apply Complex.ofReal_injective
  rw [ofReal_E2]
  set 𝒜 := univ.filter (fun A : Finset ι => Q ⊆ A) with h𝒜
  set s : Finset ι → ℂ := fun I => (-1 : ℂ) ^ (Q.card + I.card) with hs
  have hX : ∀ ω ω', ((Complex.normSq (swapDiff Q f ω ω') : ℝ) : ℂ) =
      ∑ A ∈ 𝒜, ∑ I ∈ Q.powerset, ∑ A' ∈ 𝒜, ∑ I' ∈ Q.powerset, (s I * s I') *
        (P.anova A f (sel (fun j => decide (j ∈ I)) ω ω') *
          cj (P.anova A' f (sel (fun j => decide (j ∈ I')) ω ω'))) := by
    intro ω ω'
    rw [← Complex.mul_conj, P.swapDiff_eq_sum_anova]
    simp only [swapDiff, map_sum, map_mul, map_pow, map_neg, map_one, piecewise_eq_sel]
    simp only [sum_mul]
    simp only [mul_sum]
    refine sum_congr rfl fun A _ => sum_congr rfl fun I _ => sum_congr rfl fun A' _ =>
      sum_congr rfl fun I' _ => ?_
    simp only [hs]
    ring
  simp only [hX]
  simp only [P.E2_sum, P.E2_const_mul, P.E2_anova]
  -- collapse the inner sums
  have hin : ∀ A ∈ 𝒜, ∀ I ∈ Q.powerset,
      ∑ A' ∈ 𝒜, ∑ I' ∈ Q.powerset, s I * s I' *
        (if A = A' ∧ ∀ j ∈ A, decide (j ∈ I) = decide (j ∈ I') then
          P.ip (P.anova A f) (P.anova A' f) else 0) = ((P.nsq (P.anova A f) : ℝ) : ℂ) := by
    intro A hA I hI
    simp only [h𝒜, mem_filter, mem_univ, true_and] at hA
    rw [sum_eq_single_of_mem A (by simp [h𝒜, hA]) (fun A' _ hA' => sum_eq_zero fun I' _ => by
      rw [if_neg (fun h => hA' h.1.symm)]; ring)]
    rw [sum_eq_single_of_mem I hI (fun I' hI' hII' => by
      rw [if_neg]; · ring
      rintro ⟨-, h⟩
      apply hII'
      ext j
      by_cases hj : j ∈ A
      · have := h j hj
        simp only [decide_eq_decide] at this
        exact this.symm
      · have h1 : j ∉ I := fun h' => hj (hA (mem_powerset.1 hI h'))
        have h2 : j ∉ I' := fun h' => hj (hA (mem_powerset.1 hI' h'))
        simp [h1, h2])]
    rw [if_pos ⟨rfl, fun _ _ => rfl⟩, ofReal_nsq]
    have : s I * s I = 1 := by
      simp only [hs, ← pow_add]
      rw [show Q.card + I.card + (Q.card + I.card) = 2 * (Q.card + I.card) by ring, pow_mul]
      simp
    rw [this, one_mul]
  rw [sum_congr rfl fun A hA => sum_congr rfl fun I hI => hin A hA I hI]
  simp only [sum_const, card_powerset, nsmul_eq_mul]
  push_cast
  rw [mul_sum]

/-- (eq:swaps), left equality: `∑_{|Q|=R} E|Δ_Q f|² = 2^R ∑_A binom(|A|,R) ‖f_A‖²`. -/
theorem sum_E2_swapDiff (R : ℕ) (f : (∀ i, Ω i) → ℂ) :
    ∑ Q ∈ powersetCard R (univ : Finset ι),
        P.E2 (fun ω ω' => Complex.normSq (swapDiff Q f ω ω')) =
      2 ^ R * ∑ A, ((A.card.choose R : ℕ) : ℝ) * P.nsq (P.anova A f) := by
  rw [sum_congr rfl fun Q hQ => by rw [P.E2_swapDiff, (mem_powersetCard.1 hQ).2], ← mul_sum]
  congr 1
  rw [sum_comm' (t' := univ) (s' := fun A => powersetCard R A) (by
    intro Q A
    simp only [mem_powersetCard, mem_filter, mem_univ, true_and, subset_univ]
    tauto)]
  refine sum_congr rfl fun A _ => ?_
  rw [sum_const, card_powersetCard, nsmul_eq_mul]

/-- Tail from binomial moments: for `R ≤ k`, `binom(k,R) 2^R tail_k f ≤ ∑_{|Q|=R} E|Δ_Q f|²`. -/
theorem choose_mul_tail_le {R k : ℕ} (f : (∀ i, Ω i) → ℂ) :
    ((k.choose R : ℕ) : ℝ) * 2 ^ R * P.tail k f ≤
      ∑ Q ∈ powersetCard R (univ : Finset ι),
        P.E2 (fun ω ω' => Complex.normSq (swapDiff Q f ω ω')) := by
  rw [P.sum_E2_swapDiff, tail, mul_comm _ (2 ^ R : ℝ), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [mul_sum]
  calc ∑ A ∈ univ.filter (fun A : Finset ι => k < A.card),
        ((k.choose R : ℕ) : ℝ) * P.nsq (P.anova A f)
      ≤ ∑ A ∈ univ.filter (fun A : Finset ι => k < A.card),
        ((A.card.choose R : ℕ) : ℝ) * P.nsq (P.anova A f) := by
        refine sum_le_sum fun A hA => ?_
        simp only [mem_filter, mem_univ, true_and] at hA
        refine mul_le_mul_of_nonneg_right ?_ (P.nsq_nonneg _)
        exact_mod_cast Nat.choose_le_choose R hA.le
    _ ≤ ∑ A, ((A.card.choose R : ℕ) : ℝ) * P.nsq (P.anova A f) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun A _ _ => mul_nonneg (by positivity) (P.nsq_nonneg _)

end PW

/-- `k^R ≤ R^R binom(k,R)` for `R ≤ k`, i.e. `binom(k,R) ≥ (k/R)^R`. -/
theorem pow_le_choose_mul {R k : ℕ} (hRk : R ≤ k) : k ^ R ≤ R ^ R * k.choose R := by
  have hfac : 0 < R.factorial := R.factorial_pos
  refine Nat.le_of_mul_le_mul_right ?_ hfac
  have h1 : k ^ R * R.factorial = ∏ i ∈ range R, (k * (R - i)) := by
    rw [prod_mul_distrib, prod_const, card_range, ← Nat.descFactorial_eq_prod_range,
      Nat.descFactorial_self]
  have h2 : R ^ R * k.choose R * R.factorial = ∏ i ∈ range R, (R * (k - i)) := by
    rw [prod_mul_distrib, prod_const, card_range, ← Nat.descFactorial_eq_prod_range,
      Nat.descFactorial_eq_factorial_mul_choose]
    ring
  rw [h1, h2]
  refine prod_le_prod' fun i hi => ?_
  have hi : i < R := mem_range.1 hi
  have h3 : R * i ≤ k * i := Nat.mul_le_mul_right i hRk
  rw [Nat.mul_sub, Nat.mul_sub, mul_comm R k]
  omega

namespace PW

variable (P : PW Ω)

/-- Tail corollary with the paper's constant: for `1 ≤ R ≤ k`,
`tail_k f ≤ (R/k)^R 2^{-R} ∑_{|Q|=R} E|Δ_Q f|²`. -/
theorem tail_le_swaps {R k : ℕ} (hR : 1 ≤ R) (hRk : R ≤ k) (f : (∀ i, Ω i) → ℂ) :
    P.tail k f ≤ ((R : ℝ) / k) ^ R * (1 / 2) ^ R *
      ∑ Q ∈ powersetCard R (univ : Finset ι),
        P.E2 (fun ω ω' => Complex.normSq (swapDiff Q f ω ω')) := by
  have hk : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hRpos : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
  have hmain := P.choose_mul_tail_le (R := R) (k := k) f
  have hpow : ((k : ℝ) / R) ^ R ≤ ((k.choose R : ℕ) : ℝ) := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    have := pow_le_choose_mul hRk
    calc (k : ℝ) ^ R ≤ ((R ^ R * k.choose R : ℕ) : ℝ) := by exact_mod_cast this
      _ = _ := by push_cast; ring
  have ht := P.tail_nonneg k f
  have hmain' : ((k : ℝ) / R) ^ R * 2 ^ R * P.tail k f ≤ ∑ Q ∈ powersetCard R (univ : Finset ι),
      P.E2 (fun ω ω' => Complex.normSq (swapDiff Q f ω ω')) :=
    le_trans (by gcongr) hmain
  have hc : ((R : ℝ) / k) ^ R * (1 / 2) ^ R * (((k : ℝ) / R) ^ R * 2 ^ R) = 1 := by
    rw [← mul_pow, ← mul_pow, ← mul_pow]
    rw [show (R : ℝ) / k * (1 / 2) * (k / R * 2) = 1 by field_simp]
    simp
  calc P.tail k f = ((R : ℝ) / k) ^ R * (1 / 2) ^ R * (((k : ℝ) / R) ^ R * 2 ^ R * P.tail k f) := by
        rw [← mul_assoc, hc, one_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_left hmain' (by positivity)

end PW

end CriticalCounting.Walks.Prop31.Anova
