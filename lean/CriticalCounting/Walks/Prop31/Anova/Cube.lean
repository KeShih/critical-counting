import CriticalCounting.Walks.Prop31.Anova.Selector

/-!
# Conjunctions of two-bit tests on fair bits: truncated decision trees

Paper (§4, "Restoring legality"): *"On fair bits, read the at most two remaining bits of an
undecided test. Conditional on previous answers it fails with probability at least `1/4`.
Truncating after `ℓ` rounds costs at most `(3/4)^ℓ` in squared error and gives a decision tree of
degree at most `2ℓ`."*

A *test* (`IsTest2`) is a `{0,1}`-valued function depending on at most two coordinates.  For a
finite family of tests on the fair-bit space we construct, by induction on `ℓ`, an approximant
`T` of the conjunction `ψ = ∏_k t_k` with ANOVA order `≤ 2ℓ` and `‖ψ - T‖² ≤ (3/4)^ℓ`
(`cube_approx`).  Hence the squared tail of `ψ` above order `2ℓ` is at most `(3/4)^ℓ`
(`cube_tail`).

The decision tree is encoded by the recursion rather than as a data structure: at a round, if
some test `t` (depending on the bits in `S`, `|S| ≤ 2`) is non-constant, read the bits of `S`;
on each branch `ζ` the tests restricted to `ζ` form a new family, approximated by induction; the
branch approximant is averaged over the bits of `S` (an `L²` contraction that keeps the order and
makes it independent of the read bits) and multiplied by the value of `t` on the branch.  The
squared error is `∑_ζ P(ζ) t(ζ) (error on ζ) ≤ P(t = 1) (3/4)^ℓ ≤ (3/4)^{ℓ+1}` since a
non-constant `{0,1}` function of at most two fair bits vanishes with probability `≥ 1/4`.

No deviations.
-/

namespace CriticalCounting.Walks.Prop31.Anova

open Finset Function

set_option linter.unusedSectionVars false

universe u v

/-- A test: `{0,1}`-valued and depending on at most two coordinates. -/
structure IsTest2 {ι : Type u} {Ω : ι → Type v} (t : (∀ i, Ω i) → ℂ) : Prop where
  bool : ∀ ω, t ω = 0 ∨ t ω = 1
  local2 : ∃ S : Finset ι, S.card ≤ 2 ∧ DepOn S t

lemma prod_bool01 {κ X : Type*} (s : Finset κ) (t : κ → X → ℂ)
    (ht : ∀ k ∈ s, ∀ x, t k x = 0 ∨ t k x = 1) (x : X) :
    (∏ k ∈ s, t k x) = 0 ∨ (∏ k ∈ s, t k x) = 1 :=
  Finset.prod_induction _ (fun z => z = 0 ∨ z = 1)
    (fun a b ha hb => by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp)
    (Or.inr rfl) (fun k hk => ht k hk x)

lemma normSq_le_one_of_bool {z : ℂ} (h : z = 0 ∨ z = 1) : Complex.normSq z ≤ 1 := by
  rcases h with rfl | rfl <;> simp

variable {ι : Type u} [Fintype ι] [DecidableEq ι]

/-- Real form of `fair_E_agree`. -/
lemma fair_E_agree_real (A : Finset ι) (b : ι → Bool) :
    (fair ι).E (fun c => if ∀ j ∈ A, c j = b j then (1 : ℝ) else 0) = (1 / 2 : ℝ) ^ A.card := by
  apply Complex.ofReal_injective
  rw [PW.ofReal_E]
  have : (fun c : ι → Bool => (((if ∀ j ∈ A, c j = b j then (1 : ℝ) else 0) : ℝ) : ℂ)) =
      fun c => if ∀ j ∈ A, c j = b j then (1 : ℂ) else 0 := by
    funext c; split_ifs <;> simp
  rw [this, fair_E_agree]
  push_cast
  ring

/-- A non-constant test on fair bits passes with probability at most `3/4`. -/
lemma E_test_le {t : (ι → Bool) → ℂ} (ht : IsTest2 t) {b₁ b₂ : ι → Bool}
    (hne : t b₁ ≠ t b₂) : (fair ι).E (fun b => (t b).re) ≤ 3 / 4 := by
  obtain ⟨S, hS2, hS⟩ := ht.local2
  -- a zero of `t`
  obtain ⟨b₀, hb₀⟩ : ∃ b₀, t b₀ = 0 := by
    rcases ht.bool b₁ with h1 | h1
    · exact ⟨b₁, h1⟩
    rcases ht.bool b₂ with h2 | h2
    · exact ⟨b₂, h2⟩
    exact absurd (h1.trans h2.symm) hne
  have hpt : ∀ b, (t b).re ≤ 1 - (if ∀ j ∈ S, b j = b₀ j then (1 : ℝ) else 0) := by
    intro b
    split_ifs with h
    · rw [hS b b₀ h, hb₀]; simp
    · rcases ht.bool b with h' | h' <;> simp [h']
  calc (fair ι).E (fun b => (t b).re)
      ≤ (fair ι).E (fun b => 1 - (if ∀ j ∈ S, b j = b₀ j then (1 : ℝ) else 0)) := (fair ι).E_mono hpt
    _ = 1 - (1 / 2 : ℝ) ^ S.card := by rw [PW.E_sub, PW.E_const, fair_E_agree_real]
    _ ≤ 3 / 4 := by
        have : (1 / 2 : ℝ) ^ 2 ≤ (1 / 2 : ℝ) ^ S.card :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hS2
        linarith [show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]

/-- Truncated decision trees: a conjunction of tests on fair bits has an approximant of order
`≤ 2ℓ` within squared error `(3/4)^ℓ`. -/
theorem cube_approx {κ : Type*} [Fintype κ] (ℓ : ℕ) :
    ∀ t : κ → (ι → Bool) → ℂ, (∀ k, IsTest2 (t k)) →
      ∃ T : (ι → Bool) → ℂ, (fair ι).LowOrder (2 * ℓ) T ∧
        (fair ι).nsq (fun b => (∏ k, t k b) - T b) ≤ (3 / 4 : ℝ) ^ ℓ := by
  induction ℓ with
  | zero =>
    intro t ht
    refine ⟨fun _ => 0, PW.lowOrder_zero _, ?_⟩
    simp only [sub_zero, pow_zero]
    calc (fair ι).nsq (fun b => ∏ k, t k b) ≤ (fair ι).E (fun _ => (1 : ℝ)) :=
          (fair ι).E_mono fun b => normSq_le_one_of_bool
            (prod_bool01 univ t (fun k _ => (ht k).bool) b)
      _ = 1 := (fair ι).E_const 1
  | succ ℓ ih =>
    intro t ht
    by_cases hc : ∀ k b b', t k b = t k b'
    · -- all tests are constant: the conjunction is constant
      refine ⟨fun b => ∏ k, t k b, ?_, ?_⟩
      · refine PW.lowOrder_of_depOn (S := ∅) (fun b b' _ => ?_) (by simp)
        exact prod_congr rfl fun k _ => hc k b b'
      · simp only [sub_self]
        simp [PW.nsq, PW.E]
        positivity
    push Not at hc
    obtain ⟨k₀, b₁, b₂, hne⟩ := hc
    obtain ⟨S, hS2, hS⟩ := (ht k₀).local2
    -- the branch key: the bits of `S`
    set key : (ι → Bool) → (ι → Bool) := fun b => S.piecewise b (fun _ => false) with hkey
    have hkeyS : ∀ b, ∀ j ∈ S, key b j = b j := fun b j hj => by simp [hkey, hj]
    have hkey_dep : ∀ b b' : ι → Bool, (∀ j ∈ S, b j = b' j) → key b = key b' := by
      intro b b' h
      funext j
      by_cases hj : j ∈ S <;> simp [hkey, hj, h j]
    have hpw_key : ∀ b, S.piecewise (key b) b = b := by
      intro b; funext j; by_cases hj : j ∈ S <;> simp [hkey, hj]
    have ht₀key : ∀ b, t k₀ (key b) = t k₀ b := fun b => hS _ _ (hkeyS b)
    -- restricted families
    have htr : ∀ ζ : ι → Bool, ∀ k, IsTest2 (fun b => t k (S.piecewise ζ b)) := by
      intro ζ k
      obtain ⟨Sk, hSk2, hSk⟩ := (ht k).local2
      refine ⟨fun b => (ht k).bool _, Sk, hSk2, fun b b' h => hSk _ _ fun j hj => ?_⟩
      by_cases hjS : j ∈ S <;> simp [hjS, h j hj]
    choose Tz hTz1 hTz2 using fun ζ => ih (fun k b => t k (S.piecewise ζ b)) (htr ζ)
    set ψz : (ι → Bool) → (ι → Bool) → ℂ := fun ζ b => ∏ k, t k (S.piecewise ζ b) with hψz
    have hψz_ind : ∀ ζ, ∀ j ∈ S, IndepOf j (ψz ζ) := by
      intro ζ j hj b a
      simp only [hψz]
      refine prod_congr rfl fun k _ => ?_
      congr 1
      funext i
      by_cases hi : i ∈ S
      · simp [hi]
      · have : i ≠ j := by rintro rfl; exact hi hj
        simp [hi, this]
    refine ⟨fun b => t k₀ b * (fair ι).avg S (Tz (key b)) b, ?_, ?_⟩
    · -- order
      have heq : (fun b => t k₀ b * (fair ι).avg S (Tz (key b)) b) = fun b =>
          ∑ ζ, (if key b = ζ then t k₀ ζ else 0) * (fair ι).avg S (Tz ζ) b := by
        funext b
        rw [sum_eq_single_of_mem (key b) (mem_univ _) (fun ζ _ hζ => by
          rw [if_neg (Ne.symm hζ), zero_mul]), if_pos rfl, ht₀key]
      rw [heq]
      refine PW.lowOrder_sum _ fun ζ _ => ?_
      have h1 : (fair ι).LowOrder 2 (fun b => if key b = ζ then t k₀ ζ else 0) := by
        refine PW.lowOrder_of_depOn (S := S) (fun b b' h => ?_) hS2
        simp only [hkey_dep b b' h]
      have := h1.mul ((hTz1 ζ).avg S)
      exact this.mono (by omega)
    · -- error
      set e : (ι → Bool) → (ι → Bool) → ℝ :=
        fun ζ b => Complex.normSq ((fair ι).avg S (fun b => ψz ζ b - Tz ζ b) b) with he
      have hpt : ∀ b, Complex.normSq ((∏ k, t k b) - t k₀ b * (fair ι).avg S (Tz (key b)) b) =
          ∑ ζ, ((if key b = ζ then (t k₀ ζ).re else 0) * e ζ b) := by
        intro b
        rw [sum_eq_single_of_mem (key b) (mem_univ _) (fun ζ _ hζ => by
          rw [if_neg (Ne.symm hζ), zero_mul]), if_pos rfl, ht₀key]
        have hψ : (∏ k, t k b) = ψz (key b) b := by simp only [hψz, hpw_key]
        rcases (ht k₀).bool b with h0 | h1
        · rw [h0, hψ]
          have : ψz (key b) b = 0 := by
            simp only [hψz, hpw_key]
            exact prod_eq_zero (mem_univ k₀) h0
          simp [this]
        · rw [h1, hψ, one_mul, Complex.one_re, one_mul, he]
          simp only
          rw [(fair ι).avg_sub, (fair ι).avg_of_indep (hψz_ind (key b))]
      have hE : (fair ι).nsq (fun b => (∏ k, t k b) - t k₀ b * (fair ι).avg S (Tz (key b)) b) =
          ∑ ζ, (fair ι).E (fun b => if key b = ζ then (t k₀ ζ).re else 0) * (fair ι).E (e ζ) := by
        unfold PW.nsq
        simp only [hpt]
        rw [(fair ι).E_sum]
        refine sum_congr rfl fun ζ _ => ?_
        refine (fair ι).E_mul_of_depOn (S := S) (fun b b' h => by simp only [hkey_dep b b' h]) ?_
        intro j hj b a
        simp only [he]
        rw [(fair ι).avg_update hj]
      have hEe : ∀ ζ, (fair ι).E (e ζ) ≤ (3 / 4 : ℝ) ^ ℓ := fun ζ =>
        ((fair ι).nsq_avg_le S _).trans (hTz2 ζ)
      have hEind : ∀ ζ, 0 ≤ (fair ι).E (fun b => if key b = ζ then (t k₀ ζ).re else 0) := by
        intro ζ
        refine (fair ι).E_nonneg fun b => ?_
        split_ifs
        · rcases (ht k₀).bool ζ with h | h <;> simp [h]
        · exact le_rfl
      have hsum : ∑ ζ, (fair ι).E (fun b => if key b = ζ then (t k₀ ζ).re else 0) =
          (fair ι).E (fun b => (t k₀ b).re) := by
        rw [← (fair ι).E_sum]
        congr 1
        funext b
        rw [sum_ite_eq, if_pos (mem_univ _), ht₀key]
      rw [hE]
      calc ∑ ζ, (fair ι).E (fun b => if key b = ζ then (t k₀ ζ).re else 0) * (fair ι).E (e ζ)
          ≤ ∑ ζ, (fair ι).E (fun b => if key b = ζ then (t k₀ ζ).re else 0) * (3 / 4 : ℝ) ^ ℓ :=
            sum_le_sum fun ζ _ => mul_le_mul_of_nonneg_left (hEe ζ) (hEind ζ)
        _ = (fair ι).E (fun b => (t k₀ b).re) * (3 / 4 : ℝ) ^ ℓ := by rw [← sum_mul, hsum]
        _ ≤ 3 / 4 * (3 / 4 : ℝ) ^ ℓ :=
            mul_le_mul_of_nonneg_right (E_test_le (ht k₀) hne) (by positivity)
        _ = (3 / 4 : ℝ) ^ (ℓ + 1) := by ring

/-- The squared tail of a conjunction of tests on fair bits above order `2ℓ` is at most
`(3/4)^ℓ`. -/
theorem cube_tail {κ : Type*} [Fintype κ] (t : κ → (ι → Bool) → ℂ) (ht : ∀ k, IsTest2 (t k))
    (ℓ : ℕ) : (fair ι).tail (2 * ℓ) (fun b => ∏ k, t k b) ≤ (3 / 4 : ℝ) ^ ℓ := by
  obtain ⟨T, hT, hnsq⟩ := cube_approx ℓ t ht
  exact (PW.tail_le_of_lowOrder hT).trans hnsq

end CriticalCounting.Walks.Prop31.Anova
