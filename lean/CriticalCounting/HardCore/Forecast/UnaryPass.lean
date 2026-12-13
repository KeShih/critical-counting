import CriticalCounting.HardCore.Forecast.LayerEnergy
import Mathlib.Algebra.BigOperators.Field

/-!
# Product law of unary screening before chronological selection

All screening predicates are unary after fixing a coarse branch. Only these
screens are used to change the product law. Additional joint tests stay in a
separate selector. If a screen has zero probability, the auxiliary product
uses its original marginal and no estimate on that auxiliary law is needed.

Review notes (UnaryPass). Proved: for a finite product μ = ⊗μ_i with genuinely unary screens good_i, let ν_i be μ_i conditioned on good_i, with ν_i := μ_i when the pass mass p_i is 0. Each ν_i is a probability law, and μ_i·1[good_i] = p_i·ν_i exactly; there is no division at null screens (`screen_point`). Hence μ = P·ν on passing atoms, where P = ∏p_i, and LayerEnergy's `hdom` holds for any selector list whose validity implies every unary pass (`screened_domination`, `screened_of_unary`). Only the unary passes are conditioned on; the binary chronology tests remain in the selector. `screened_recovery` asks for the ν-tail bound e only when every p_i > 0. If P = 0, the masked target vanishes μ-a.e. and the bound holds trivially, though it is not sharp. When P = 0, ν is a hybrid of conditioned and unconditioned marginals and is not the paper's passing product. No lower bound on p_i is used here, but this is bookkeeping only. In Appendix E the tail estimate under ν is proved through the density bound e^{2a'L}, which relies on discarding coarse data with a unary pass probability below e^{-a'L}. Such branches should be discarded at branch level (r_c = 0, cost charged to d in `branch_energy`) rather than covered by `he`. The ν-truncation used here is the everywhere-defined ANOVA truncation with sup bound B·Σ_{i≤k}C(m,i)2^i, not the paper's zero-extended projection; the selector makes the two agree. Not done here:
- identifying a coarse dyadic branch with an independent product (`hpush`), and the paper's groups with these coordinates and with the blocks of `branch_energy`;
- identifying internal ordered legality and the single-word geometric tests with `good`, and the global earlier-emission/later-arrival chronology with binary SelectorCNF tests;
- the tail estimate `he` (order induction (I)/(II), profile chord bounds, union-prior score tail, swap argument under ν);
- the discard and virtual-readout costs;
- composing into `branch_energy`/`union_bound` over the O(L) levels, and the dyadic common projection onto span D_t(h).

Contributed through the Dot helper handoff resumed-forecast-20261213/validity/unary-pass (sha256 07a24f8b...); rechecked here.
-/

noncomputable section

namespace CriticalCounting.ForecastLayers

open Finset Seeds Integration Fourier

variable {m : ℕ} {Ω : Fin m → Type*}

lemma screened_of_unary (tests : List (SelectorCNF.Test Ω)) (good : ∀ i, Ω i → Prop)
    (ht : ∀ i, SelectorCNF.unary (Ω := Ω) i (good i) ∈ tests)
    (x : ∀ i, Ω i) (hx : SelectorCNF.Holds tests x) : ∀ i, good i (x i) :=
  fun i => hx (SelectorCNF.unary (Ω := Ω) i (good i)) (ht i)

variable [∀ i, Fintype (Ω i)] {μ : ∀ i, Ω i → ℝ}

def screenMass (μ : ∀ i, Ω i → ℝ) (good : ∀ i, Ω i → Prop)
    [∀ i, DecidablePred (good i)] (i : Fin m) : ℝ :=
  ∑ ω, if good i ω then μ i ω else 0

def screenLaw (μ : ∀ i, Ω i → ℝ) (good : ∀ i, Ω i → Prop)
    [∀ i, DecidablePred (good i)] (i : Fin m) (ω : Ω i) : ℝ :=
  if screenMass μ good i = 0 then μ i ω
  else (if good i ω then μ i ω else 0) / screenMass μ good i

variable (good : ∀ i, Ω i → Prop) [∀ i, DecidablePred (good i)]

lemma screenMass_nonneg (hμ0 : ∀ i ω, 0 ≤ μ i ω) (i : Fin m) :
    0 ≤ screenMass μ good i := by
  unfold screenMass
  refine sum_nonneg fun ω _ => ?_
  split_ifs
  · exact hμ0 i ω
  · exact le_rfl

lemma screenMass_le_one (hμ0 : ∀ i ω, 0 ≤ μ i ω) (hμ1 : ∀ i, ∑ ω, μ i ω = 1)
    (i : Fin m) : screenMass μ good i ≤ 1 := by
  unfold screenMass
  rw [← hμ1 i]
  refine sum_le_sum fun ω _ => ?_
  split_ifs
  · exact le_rfl
  · exact hμ0 i ω

lemma screenLaw_nonneg (hμ0 : ∀ i ω, 0 ≤ μ i ω) (i : Fin m) (ω : Ω i) :
    0 ≤ screenLaw μ good i ω := by
  by_cases h : screenMass μ good i = 0
  · rw [screenLaw, if_pos h]
    exact hμ0 i ω
  · rw [screenLaw, if_neg h]
    refine div_nonneg ?_ (screenMass_nonneg good hμ0 i)
    split_ifs
    · exact hμ0 i ω
    · exact le_rfl

lemma screenLaw_sum (hμ1 : ∀ i, ∑ ω, μ i ω = 1) (i : Fin m) :
    ∑ ω, screenLaw μ good i ω = 1 := by
  by_cases h : screenMass μ good i = 0
  · simpa only [screenLaw, if_pos h] using hμ1 i
  · simp only [screenLaw, if_neg h, ← Finset.sum_div]
    exact div_self h

/-- On a null screen the nonnegative numerator vanishes at every atom. -/
lemma screen_point (hμ0 : ∀ i ω, 0 ≤ μ i ω) (i : Fin m) (ω : Ω i) :
    (if good i ω then μ i ω else 0) = screenMass μ good i * screenLaw μ good i ω := by
  by_cases h : screenMass μ good i = 0
  · have hn (u : Ω i) : 0 ≤ (if good i u then μ i u else 0) := by
      split_ifs
      · exact hμ0 i u
      · exact le_rfl
    have hw : (if good i ω then μ i ω else 0) ≤ screenMass μ good i :=
      single_le_sum (f := fun u => if good i u then μ i u else 0)
        (fun u _ => hn u) (mem_univ ω)
    rw [h, zero_mul]
    exact le_antisymm (hw.trans_eq h) (hn ω)
  · unfold screenLaw
    rw [if_neg h, mul_comm, div_mul_cancel₀ _ h]

theorem screen_probability (hμ0 : ∀ i ω, 0 ≤ μ i ω) (hμ1 : ∀ i, ∑ ω, μ i ω = 1) :
    0 ≤ (∏ i, screenMass μ good i) ∧ (∏ i, screenMass μ good i) ≤ 1 :=
  ⟨prod_nonneg fun i _ => screenMass_nonneg good hμ0 i,
    prod_le_one (fun i _ => screenMass_nonneg good hμ0 i)
      (fun i _ => screenMass_le_one good hμ0 hμ1 i)⟩

theorem screen_product (hμ0 : ∀ i ω, 0 ≤ μ i ω)
    (x : ∀ i, Ω i) (hx : ∀ i, good i (x i)) :
    pmass μ x = (∏ i, screenMass μ good i) * pmass (screenLaw μ good) x := by
  unfold pmass
  rw [← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by
    simpa only [if_pos (hx i)] using screen_point good hμ0 i (x i)

theorem screen_support (hμ0 : ∀ i ω, 0 ≤ μ i ω) (hp : ∀ i, 0 < screenMass μ good i)
    (x : ∀ i, Ω i) (hx : 0 < pmass (screenLaw μ good) x) : ∀ i, good i (x i) := by
  intro i
  by_contra h
  have hh := screen_point good hμ0 i (x i)
  rw [if_neg h] at hh
  have hz := (mul_eq_zero.mp hh.symm).resolve_left (hp i).ne'
  unfold pmass at hx
  exact hx.ne' (prod_eq_zero (mem_univ i) hz)

/-- Only the screens, not the joint chronology predicate, were conditioned on. -/
theorem screened_domination (hμ0 : ∀ i ω, 0 ≤ μ i ω)
    (tests : List (SelectorCNF.Test Ω))
    (hscreen : ∀ x, SelectorCNF.Holds tests x → ∀ i, good i (x i))
    (x : ∀ i, Ω i) :
    pmass μ x * (SelectorCNF.value tests x)^2 ≤
      (∏ i, screenMass μ good i) * pmass (screenLaw μ good) x :=
  masked_domination tests _ (screenLaw_nonneg good hμ0)
    (prod_nonneg fun i _ => screenMass_nonneg good hμ0 i)
    (fun y hy => screen_product good hμ0 y (hscreen y hy)) x

variable [∀ i, DecidableEq (Ω i)]

/-- The passing-law tail estimate is required only for strictly positive
individual pass probabilities. In particular no inverse probability appears
in the bound, even if the probability of all screens is tiny or zero. -/
theorem screened_recovery (hμ0 : ∀ i ω, 0 ≤ μ i ω) (hμ1 : ∀ i, ∑ ω, μ i ω = 1)
    (tests : List (SelectorCNF.Test Ω))
    (hscreen : ∀ x, SelectorCNF.Holds tests x → ∀ i, good i (x i))
    (f : (∀ i, Ω i) → ℝ) (j k : ℕ) (B e : ℝ) (hf : ∀ x, |f x| ≤ B)
    (he : (∀ i, 0 < screenMass μ good i) →
      ∑ x, pmass (screenLaw μ good) x * (f x - anovaTrunc (screenLaw μ good) k f x)^2 ≤ e) :
    ∃ g : (∀ i, Ω i) → ℝ, (∑ x, pmass μ x *
      (SelectorCNF.value tests x * f x - anovaTrunc μ (j+k) g x)^2) ≤
      validityCost m j k B (∏ i, screenMass μ good i) e := by
  let P := ∏ i, screenMass μ good i
  let ν := screenLaw μ good
  let r := ∑ x, pmass ν x * (f x - anovaTrunc ν k f x)^2
  have hP : 0 ≤ P := (screen_probability good hμ0 hμ1).1
  have hr : P * r ≤ P * e := by
    rcases hP.eq_or_lt with hz | hp
    · rw [← hz, zero_mul, zero_mul]
    · have hpos (i : Fin m) : 0 < screenMass μ good i := by
        apply lt_of_le_of_ne (screenMass_nonneg good hμ0 i)
        intro h
        apply hp.ne'
        unfold P
        exact prod_eq_zero (mem_univ i) h.symm
      exact mul_le_mul_of_nonneg_left (he hpos) hP
  obtain ⟨g,hg⟩ := selector_recovery hμ0 hμ1 (screenLaw_nonneg good hμ0)
    (screenLaw_sum good hμ1) tests f j k B P r hf hP
    (screened_domination good hμ0 tests hscreen) le_rfl
  refine ⟨g,hg.trans ?_⟩
  unfold validityCost
  exact add_le_add (mul_le_mul_of_nonneg_left hr (by norm_num : (0:ℝ) ≤ 2)) le_rfl

end CriticalCounting.ForecastLayers
