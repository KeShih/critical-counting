import CriticalCounting.Walks.Prop31.Anova.Cube
import CriticalCounting.Walks.Prop31.Anova.SelectorMass

/-!
# Restoring legality: exponential ANOVA tails of conjunctions of unary and binary tests

Paper (§4, "Restoring legality"): *"For a conjunction of unary and binary tests of independent
coordinates the squared tail above order `r` is `O(e^{-cr})`. On fair bits, read the at most two
remaining bits of an undecided test. ... Truncating after `ℓ` rounds costs at most `(3/4)^ℓ` in
squared error and gives a decision tree of degree at most `2ℓ`. For general coordinates, draw two
independent values each and choose one by a fair bit. ... At least half the mass of orders above
`r` reaches degree at least `⌊r/2⌋`."*  and the product step that follows (*"Multiply by the
conjunction ... The resulting order `k+r` gives the required single-scale bound."*).

Main results (all constants explicit and absolute).
* `tail_conj_le`: for any finite family of tests (`{0,1}`-valued, each depending on at most two
  coordinates) on any finite product space,
  `tail_r(∏_k t_k) ≤ 2 (3/4)^{⌊⌊r/2⌋/2⌋}`.
* `tail_conjUB_le`: the same for `ψ(ω) = ∏_j 1[U_j(ω_j)] ∏_{i,j} 1[W_ij(ω_i, ω_j)]`
  (Boolean predicates; trivial `W_ij` give the paper's `i < j` form, see `tail_conjFin_le`).
* `tail_conjSet_le`: blueprint A6 verbatim on `Fin m` with set-valued tests and the bound
  `2 (3/4)^{⌊r/4⌋}`.
* `tail_mul_conj_le`: if `g` has order `≤ k` and `|g| ≤ M` on the support then
  `tail_{k+r}(g ψ) ≤ 2 M² (3/4)^{⌊⌊r/2⌋/2⌋}` (the product step of the paper).

Proof: `tail_r(ψ) ≤ 2 E_{ω₀ω₁} tail_{⌊r/2⌋}(b ↦ ψ(sel b ω₀ ω₁))` (selector coupling,
`tail_le_two_E2_tail_fair`); for each pair the function of the bits is again a conjunction of
tests (`IsTest2.sel`), whose tail above `2ℓ ≤ ⌊r/2⌋` is at most `(3/4)^ℓ` (`cube_tail`).

The paper's `O(e^{-cr})` is made explicit as `2 (3/4)^{⌊⌊r/2⌋/2⌋} ≤ 2 (4/3)^{3/2} (3/4)^{r/4}`.
-/

namespace CriticalCounting.Walks.Prop31.Anova

open Finset Function

set_option linter.unusedSectionVars false

universe u v

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {Ω : ι → Type v} [∀ i, Fintype (Ω i)]

/-- A test on the product space, read through a fair-bit selection, is a test on the bits. -/
lemma IsTest2.sel {t : (∀ i, Ω i) → ℂ} (ht : IsTest2 t) (ω₀ ω₁ : ∀ i, Ω i) :
    IsTest2 (fun b : ι → Bool => t (sel b ω₀ ω₁)) := by
  obtain ⟨S, hS2, hS⟩ := ht.local2
  refine ⟨fun b => ht.bool _, S, hS2, fun b b' h => hS _ _ fun j hj => ?_⟩
  simp [Anova.sel, h j hj]

namespace PW

variable (P : PW Ω)

/-- Exponential tail of a conjunction of tests: `tail_r(∏_k t_k) ≤ 2 (3/4)^{⌊⌊r/2⌋/2⌋}`. -/
theorem tail_conj_le {κ : Type*} [Fintype κ] (t : κ → (∀ i, Ω i) → ℂ)
    (ht : ∀ k, IsTest2 (t k)) (r : ℕ) :
    P.tail r (fun ω => ∏ k, t k ω) ≤ 2 * (3 / 4 : ℝ) ^ (r / 2 / 2) := by
  refine (P.tail_le_two_E2_tail_fair r _).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  calc P.E2 (fun ω₀ ω₁ => (fair ι).tail (r / 2) (fun b => ∏ k, t k (sel b ω₀ ω₁)))
      ≤ P.E2 (fun _ _ => (3 / 4 : ℝ) ^ (r / 2 / 2)) := by
        refine P.E2_mono fun ω₀ ω₁ => ?_
        have h2 : 2 * (r / 2 / 2) ≤ r / 2 := by omega
        refine ((fair ι).tail_mono h2 _).trans ?_
        exact cube_tail (fun k b => t k (sel b ω₀ ω₁)) (fun k => (ht k).sel ω₀ ω₁) (r / 2 / 2)
    _ = (3 / 4 : ℝ) ^ (r / 2 / 2) := P.E2_const _

/-- The product step: a function of order `≤ k` bounded by `M`, times a conjunction of tests. -/
theorem tail_mul_conj_le {κ : Type*} [Fintype κ] (t : κ → (∀ i, Ω i) → ℂ)
    (ht : ∀ k, IsTest2 (t k)) {g : (∀ i, Ω i) → ℂ} {k : ℕ} {M : ℝ} (hg : P.LowOrder k g)
    (hM : ∀ ω, P.wt ω ≠ 0 → ‖g ω‖ ≤ M) (r : ℕ) :
    P.tail (k + r) (fun ω => g ω * ∏ j, t j ω) ≤ M ^ 2 * (2 * (3 / 4 : ℝ) ^ (r / 2 / 2)) :=
  (tail_mul_le_of_lowOrder (ψ := fun ω => ∏ j, t j ω) (r := r) hg hM).trans
    (mul_le_mul_of_nonneg_left (P.tail_conj_le t ht r) (sq_nonneg M))

end PW

/-- The indicator of a Boolean. -/
def ind (b : Bool) : ℂ := if b then 1 else 0

lemma ind_bool (b : Bool) : ind b = 0 ∨ ind b = 1 := by cases b <;> simp [ind]

/-- The conjunction `∏_j 1[U_j(ω_j)] ∏_{i,j} 1[W_ij(ω_i, ω_j)]` of unary and binary tests. -/
def conjUB (U : ∀ j, Ω j → Bool) (W : ∀ i j, Ω i → Ω j → Bool) (ω : ∀ i, Ω i) : ℂ :=
  (∏ j, ind (U j (ω j))) * ∏ ij : ι × ι, ind (W ij.1 ij.2 (ω ij.1) (ω ij.2))

namespace PW

variable (P : PW Ω)

/-- Exponential tail of a conjunction of unary and binary tests. -/
theorem tail_conjUB_le (U : ∀ j, Ω j → Bool) (W : ∀ i j, Ω i → Ω j → Bool) (r : ℕ) :
    P.tail r (conjUB U W) ≤ 2 * (3 / 4 : ℝ) ^ (r / 2 / 2) := by
  let t : ι ⊕ (ι × ι) → (∀ i, Ω i) → ℂ := fun k ω => match k with
    | Sum.inl j => ind (U j (ω j))
    | Sum.inr ij => ind (W ij.1 ij.2 (ω ij.1) (ω ij.2))
  have ht : ∀ k, IsTest2 (t k) := by
    rintro (j | ⟨i, j⟩)
    · refine ⟨fun ω => ind_bool _, {j}, by simp, fun ω ω' h => ?_⟩
      simp only [t, h j (mem_singleton_self j)]
    · refine ⟨fun ω => ind_bool _, {i, j}, card_le_two, fun ω ω' h => ?_⟩
      simp only [t, h i (by simp), h j (by simp)]
  have heq : conjUB U W = fun ω => ∏ k, t k ω := by
    funext ω
    rw [Fintype.prod_sum_type]
    rfl
  rw [heq]
  exact P.tail_conj_le t ht r

end PW

/-- The paper's form on `Fin m`: binary tests only for `i < j`. -/
theorem tail_conjFin_le {m : ℕ} {Ω : Fin m → Type v} [∀ i, Fintype (Ω i)] (P : PW Ω)
    (U : ∀ j, Ω j → Bool) (W : ∀ i j, Ω i → Ω j → Bool) (r : ℕ) :
    P.tail r (fun ω => (∏ j, ind (U j (ω j))) *
      ∏ ij : Fin m × Fin m, if ij.1 < ij.2 then ind (W ij.1 ij.2 (ω ij.1) (ω ij.2)) else 1) ≤
      2 * (3 / 4 : ℝ) ^ (r / 2 / 2) := by
  have := P.tail_conjUB_le U (fun i j a b => if i < j then W i j a b else true) r
  refine le_of_eq_of_le ?_ this
  congr 1
  funext ω
  simp only [conjUB]
  congr 1
  refine prod_congr rfl fun ij _ => ?_
  split_ifs <;> simp [ind]

/-- Blueprint A6 verbatim: unary tests `U_a ⊆ Ω_a`, binary tests `W_{aa'} ⊆ Ω_a × Ω_{a'}`
(`a < a'`), `ψ = ∏_a 1_{U_a}(u_a) ∏_{a<a'} 1_{W_{aa'}}(u_a, u_{a'})`; then
`τ_{>r}(ψ) ≤ 2 (3/4)^{⌊r/4⌋}`. -/
theorem tail_conjSet_le {m : ℕ} {Ω : Fin m → Type v} [∀ i, Fintype (Ω i)] (P : PW Ω)
    (U : ∀ a, Set (Ω a)) (W : ∀ a a', Set (Ω a × Ω a')) [∀ a, DecidablePred (· ∈ U a)]
    [∀ a a', DecidablePred (· ∈ W a a')] (r : ℕ) :
    P.tail r (fun ω => (∏ a, if ω a ∈ U a then (1 : ℂ) else 0) *
      ∏ aa : Fin m × Fin m, if aa.1 < aa.2 then
        (if (ω aa.1, ω aa.2) ∈ W aa.1 aa.2 then (1 : ℂ) else 0) else 1) ≤
      2 * (3 / 4 : ℝ) ^ (r / 4) := by
  have := tail_conjFin_le P (fun a x => decide (x ∈ U a))
    (fun a a' x y => decide ((x, y) ∈ W a a')) r
  rw [Nat.div_div_eq_div_mul] at this
  refine le_of_eq_of_le ?_ this
  congr 1
  funext ω
  congr 1
  · exact prod_congr rfl fun a _ => by by_cases h : ω a ∈ U a <;> simp [ind, h]
  · refine prod_congr rfl fun aa _ => ?_
    split_ifs <;> simp_all [ind]

end CriticalCounting.Walks.Prop31.Anova
