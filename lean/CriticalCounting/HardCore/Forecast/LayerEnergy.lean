import CriticalCounting.Fourier.SelectorProduct
import CriticalCounting.HardCore.Seeds.Product
import Mathlib.Data.Nat.MaxPowDiv


/-!
# Appendix E: from levelwise approximations to one common seed projection

One need not re-index the ANOVA basis by *all* the interiors of a dyadic scale.
It suffices to count those seeds that are born at the scale. A block-cylinder
uses at most one such seed per block. All other seeds are free. We compare each
approximation to the **same** target in the **original** product law. No division
by atom masses and no choice of a different projection for different branches.

Integration notes (review). Status. This module is the bookkeeping part of Appendix E, conditional on the physical estimates; it does not contain the forecast estimate itself. Proved: the residual of the kept sectors equals the energy of the omitted sectors (`keep_error`); a witness that is silent on R bounds the energy in R (`energy_le_witness`, null atoms allowed); per-level union bound with the dyadic birth-level cover, where every seed is the terminal or is born at exactly one level (`union_bound`, `dyadic_cover`), so surviving supports have at most 1 + Σ_r k_r seeds; recovery of the validity selector from the passing product to an original-product ANOVA truncation of order j+k with cost 2Pe + 2M²·4e^{-log(257/256)(j+1)} (`selector_recovery`); and per-level joining of branchwise block-cylinder approximations into a bound Σ_{A∈over S k} energy_μ(f,A) ≤ 2d + 2Σ_c w_c e_c on the original seed law for the same target (`lift_truncation`, `branch_energy`). Assumed as hypotheses, not proved here: the per-branch block-law truncation errors e_c (the order induction (I)/(II) and the replacement/chronology swap argument); the discard and virtual-readout cost d; the pushforward identity `hpush` (independence of the interior bridges given coarse data, from Seeds/Dyadic.lean but not linked); and the mass domination `hdom`. Not done in this file: the assembly over all O(L) levels, the identification with proj onto span D_t(h) (see ForecastBridge.lean), the coefficient ℓ¹/sup-norm bounds, the finer projection w_f, and the polynomial size of h.

Contributed through the Dot helper handoff resumed-forecast-20261213/validity; rechecked here.
-/

noncomputable section

namespace CriticalCounting.ForecastLayers

open Finset Integration Integration.Selector Seeds

variable {m : ℕ} {Ω : Fin m → Type*} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
  {μ : ∀ i, Ω i → ℝ}

/-- Squared energy of a single original-product sector. -/
def energy (μ : ∀ i, Ω i → ℝ) (f : (∀ i, Ω i) → ℝ) (A : Finset (Fin m)) : ℝ :=
  ∑ x, pmass μ x * (anova μ A f x)^2

lemma energy_nonneg (hμ0 : ∀ i ω, 0 ≤ μ i ω) (f : (∀ i, Ω i) → ℝ)
    (A : Finset (Fin m)) : 0 ≤ energy μ f A :=
  sum_nonneg fun x _ => mul_nonneg (pmass_nonneg hμ0 x) (sq_nonneg _)

/-- Sectors omitted when at most k of the seeds in S may be used. -/
def over (S : Finset (Fin m)) (k : ℕ) : Finset (Finset (Fin m)) :=
  univ.filter fun A => k < (A ∩ S).card

/-- Orthogonal projection retaining precisely the sectors not in R. -/
def keep (μ : ∀ i, Ω i → ℝ) (R : Finset (Finset (Fin m)))
    (f : (∀ i, Ω i) → ℝ) (x : ∀ i, Ω i) : ℝ :=
  ∑ A ∈ univ \ R, anova μ A f x

theorem keep_error (hμ1 : ∀ i, ∑ ω, μ i ω = 1)
    (R : Finset (Finset (Fin m))) (f : (∀ i, Ω i) → ℝ) :
    ∑ x, pmass μ x * (f x - keep μ R f x)^2 = ∑ A ∈ R, energy μ f A := by
  have hr (x : ∀ i, Ω i) : f x - keep μ R f x = ∑ A ∈ R, anova μ A f x := by
    apply sub_eq_iff_eq_add.mpr
    rw [add_comm]
    exact (sum_anova μ f x).symm.trans
      (sum_sdiff (subset_univ R) (f := fun A => anova μ A f x)).symm
  simp_rw [hr]
  exact anova_family_energy hμ1 f R

/-- On null atoms no condition is imposed. -/
def Silent (μ : ∀ i, Ω i → ℝ) (R : Finset (Finset (Fin m)))
    (g : (∀ i, Ω i) → ℝ) : Prop :=
  ∀ A ∈ R, ∀ x, 0 < pmass μ x → anova μ A g x = 0

/-- Any levelwise approximation controls the actual orthogonal residual. -/
theorem energy_le_witness (hμ0 : ∀ i ω, 0 ≤ μ i ω) (hμ1 : ∀ i, ∑ ω, μ i ω = 1)
    (R : Finset (Finset (Fin m))) (f g : (∀ i, Ω i) → ℝ) (hg : Silent μ R g) :
    ∑ A ∈ R, energy μ f A ≤ ∑ x, pmass μ x * (f x - g x)^2 := by
  let e := fun x => f x - g x
  have he (A : Finset (Fin m)) (x : ∀ i, Ω i) :
      anova μ A e x = anova μ A f x - anova μ A g x := by
    simp only [anova_eq_sum_anovaKernel, e, mul_sub, Finset.sum_sub_distrib]
  calc
    _ = ∑ A ∈ R, energy μ e A := by
      refine sum_congr rfl fun A hA => sum_congr rfl fun x _ => ?_
      by_cases hx : 0 < pmass μ x
      · rw [he, hg A hA x hx, sub_zero]
      · rw [le_antisymm (le_of_not_gt hx) (pmass_nonneg hμ0 x), zero_mul, zero_mul]
    _ ≤ ∑ A, energy μ e A :=
      sum_le_sum_of_subset_of_nonneg (subset_univ R) (fun A _ _ => energy_nonneg hμ0 e A)
    _ = _ := by
      rw [← keep_error hμ1 univ e]
      simp [keep, e]

/-- A sum of cylinder terms may have arbitrary dependence on seeds outside S.
The cylinder restrictions themselves need only hold at positive-mass inputs. -/
theorem silent_sum (hμ0 : ∀ i ω, 0 ≤ μ i ω) (hμ1 : ∀ i, ∑ ω, μ i ω = 1)
    {ι : Type*} (J : Finset ι) (S : Finset (Fin m)) (k : ℕ)
    (T : ι → Finset (Fin m)) (p : ι → (∀ i, Ω i) → ℝ)
    (ht : ∀ i ∈ J, (T i ∩ S).card ≤ k) (hp : ∀ i ∈ J, DependsOn (T i) (p i))
    (g : (∀ i, Ω i) → ℝ) (he : ∀ x, 0 < pmass μ x → g x = ∑ i ∈ J, p i x) :
    Silent μ (over S k) g := by
  intro A hA x hx
  rw [anova_eq_on_support hμ0 A g _ he x hx, anova_eq_sum_anovaKernel]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_eq_zero fun i hi => ?_
  rw [← anova_eq_sum_anovaKernel]
  apply anova_of_missing_coordinate hμ1 (hp i hi)
  intro hsub
  exact (not_le_of_gt (mem_filter.mp hA).2)
    ((card_le_card (inter_subset_inter hsub (Subset.refl S))).trans (ht i hi))

/-- A union bound for squared energies. No orthogonality across errors of
different approximants is assumed. The free set T pays for the terminal. -/
theorem union_bound {b : ℕ} (T : Finset (Fin m)) (S : Fin b → Finset (Fin m))
    (cover : ∀ i, i ∈ T ∨ ∃ r, i ∈ S r) (k : Fin b → ℕ) {h : ℕ}
    (budget : T.card + ∑ r, k r ≤ h) (w : Finset (Fin m) → ℝ) (hw : ∀ A, 0 ≤ w A) :
    ∑ A ∈ univ.filter (fun A : Finset (Fin m) => h.succ ≤ A.card), w A ≤
      ∑ r, ∑ A ∈ over (S r) (k r), w A := by
  classical
  have large (A : Finset (Fin m)) (hA : h.succ ≤ A.card) : ∃ r, k r < (A ∩ S r).card := by
    by_contra! no
    have hs : A ⊆ T ∪ univ.biUnion (fun r => A ∩ S r) := by
      intro i hi
      rcases cover i with ht | ⟨r, hr⟩
      · exact mem_union_left _ ht
      · exact mem_union_right _ (mem_biUnion.mpr ⟨r, mem_univ _, mem_inter.mpr ⟨hi, hr⟩⟩)
    have hb : A.card ≤ h := calc
      A.card ≤ T.card + (univ.biUnion (fun r => A ∩ S r)).card :=
        (card_le_card hs).trans (card_union_le _ _)
      _ ≤ T.card + ∑ r, k r := Nat.add_le_add_left
        (card_biUnion_le.trans (sum_le_sum fun r _ => no r)) _
      _ ≤ h := budget
    exact Nat.not_succ_le_self h (hA.trans hb)
  unfold over
  simp only [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine sum_le_sum fun A _ => ?_
  have pos (r : Fin b) (_ : r ∈ univ) : 0 ≤ if k r < (A ∩ S r).card then w A else 0 :=
    by split <;> simp [hw]
  split_ifs with hA
  · obtain ⟨r, hr⟩ := large A hA
    simpa only [if_pos hr] using single_le_sum pos (mem_univ r)
  · exact sum_nonneg pos

/-- At position j+1, the birth scale is its 2-adic valuation. -/
def midpoints {b : ℕ} (r : Fin b) : Finset (Fin (2^b)) :=
  univ.filter fun j => padicValNat 2 (j.val+1) = r.val

def terminal (b : ℕ) : Fin (2^b) := ⟨2^b - 1, by
  have : 0 < 2^b := by positivity
  omega⟩

theorem dyadic_cover (b : ℕ) (i : Fin (2^b)) :
    i ∈ ({terminal b} : Finset (Fin (2^b))) ∨ ∃ r : Fin b, i ∈ midpoints r := by
  by_cases hi : i.val + 1 = 2^b
  · exact Or.inl (mem_singleton.mpr (Fin.ext (show i.val = 2^b - 1 by omega)))
  · have hv : padicValNat 2 (i.val+1) < b := by
      by_contra! hh
      have hd : 2^b ∣ i.val+1 := dvd_trans (pow_dvd_pow _ hh) pow_padicValNat_dvd
      have := Nat.le_of_dvd (by omega) hd
      omega
    exact Or.inr ⟨⟨_, hv⟩, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩

end CriticalCounting.ForecastLayers


namespace CriticalCounting.ForecastLayers

open Finset Seeds Integration Integration.Selector Fourier

variable {m : ℕ} {Ω : Fin m → Type*} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
  {μ ν : ∀ i, Ω i → ℝ}

/-- A truncation computed in one product is low degree also in another,
even if the two supports differ. -/
theorem transferred_degree (hμ1 : ∀ i, ∑ ω, μ i ω = 1)
    (ν : ∀ i, Ω i → ℝ) (k : ℕ) (f : (∀ i, Ω i) → ℝ) :
    HasL2Degree μ k (anovaTrunc ν k f) := by
  unfold HasL2Degree
  refine sum_eq_zero fun B hB => sum_eq_zero fun x _ => ?_
  suffices he : anova μ B (anovaTrunc ν k f) x = 0 by simp [he]
  rw [anova_eq_sum_anovaKernel]
  simp only [anovaTrunc, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_eq_zero fun A hA => ?_
  rw [← anova_eq_sum_anovaKernel]
  apply anova_of_missing_coordinate hμ1 (anova_depends (μ := ν) A f)
  intro hsub
  exact Nat.not_succ_le_self k (((mem_filter.mp hB).2.trans (card_le_card hsub)).trans
    (mem_filter.mp hA).2)

omit [∀ i, DecidableEq (Ω i)] in
/-- The true mass of each passing, chronologically valid atom is dominated
by the unary normalizer times the product law after the unary passes. -/
theorem masked_domination (tests : List (SelectorCNF.Test Ω)) (P : ℝ)
    (hν0 : ∀ i ω, 0 ≤ ν i ω) (hP : 0 ≤ P)
    (h : ∀ x, SelectorCNF.Holds tests x → pmass μ x = P * pmass ν x) (x : ∀ i, Ω i) :
    pmass μ x * (SelectorCNF.value tests x)^2 ≤ P * pmass ν x := by
  classical
  by_cases hx : SelectorCNF.Holds tests x
  · simp [SelectorCNF.value, SelectorCNF.truth, hx, h x hx]
  · simpa [SelectorCNF.value, SelectorCNF.truth, hx] using
      mul_nonneg hP (pmass_nonneg hν0 x)

/-- Explicit squared-error budget for one branch. -/
def validityCost (m j k : ℕ) (B P e : ℝ) : ℝ :=
  2 * (P * e) + 2 * ((B * ∑ i ∈ range (k + 1), (m.choose i : ℝ) * 2 ^ i)^2 *
    (4 * Real.exp (-Real.log (257 / 256) * (j.succ : ℝ))))

/-- From a passing-product approximation to an *original*-product sum of
block cylinders of order at most j+k. The output is written as an actual original
ANOVA truncation, not just a function of a.e. degree at most j+k. -/
theorem selector_recovery (hμ0 : ∀ i ω, 0 ≤ μ i ω)
    (hμ1 : ∀ i, ∑ ω, μ i ω = 1) (hν0 : ∀ i ω, 0 ≤ ν i ω)
    (hν1 : ∀ i, ∑ ω, ν i ω = 1) (tests : List (SelectorCNF.Test Ω))
    (f : (∀ i, Ω i) → ℝ) (j k : ℕ) (B P e : ℝ) (hf : ∀ x, |f x| ≤ B)
    (hP : 0 ≤ P) (hdom : ∀ x, pmass μ x * (SelectorCNF.value tests x)^2 ≤ P * pmass ν x)
    (he : ∑ x, pmass ν x * (f x - anovaTrunc ν k f x)^2 ≤ e) :
    ∃ g : (∀ i, Ω i) → ℝ, (∑ x, pmass μ x *
      (SelectorCNF.value tests x * f x - anovaTrunc μ (j+k) g x)^2) ≤
      validityCost m j k B P e := by
  let a := SelectorCNF.value tests
  let w := anovaTrunc ν k f
  let M := B * ∑ i ∈ range (k + 1), (m.choose i : ℝ) * 2 ^ i
  let g := fun x => anovaTrunc μ j a x * w x
  have hw : ∀ x, |w x| ≤ M := abs_anovaTrunc_le hν0 hν1 hf k
  obtain ⟨hv, hg⟩ := validity_multiplier_transfer hμ0 hμ1 tests w j k M hw
    (transferred_degree hμ1 ν k f)
  have he' : (∑ x, pmass μ x * (a x * f x - a x * w x)^2) ≤ P * e := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left he hP)
    rw [Finset.mul_sum]
    apply sum_le_sum
    intro x _
    rw [← mul_sub, mul_pow, ← mul_assoc, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hdom x) (sq_nonneg _)
  refine ⟨g, ?_⟩
  unfold validityCost
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left he' (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left hv (by norm_num : (0 : ℝ) ≤ 2)))
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  change pmass μ x * (a x * f x - anovaTrunc μ (j+k) g x)^2 ≤
    2 * (pmass μ x * (a x * f x - a x * w x)^2) + 2 * (pmass μ x * (a x * w x - g x)^2)
  by_cases hx : 0 < pmass μ x
  · have heq : g x = anovaTrunc μ (j+k) g x := trunc_eq_on_support hμ0 hμ1 hg hx
    rw [← heq, mul_left_comm (2 : ℝ), mul_left_comm (2 : ℝ) (pmass μ x), ← mul_add]
    exact mul_le_mul_of_nonneg_left (by
      nlinarith only [sq_nonneg (a x * f x - 2 * (a x * w x) + g x)]) hx.le
  · simp [le_antisymm (le_of_not_gt hx) (pmass_nonneg hμ0 x)]

end CriticalCounting.ForecastLayers


namespace CriticalCounting.ForecastLayers

open Finset Seeds Integration Integration.Selector

variable {m p : ℕ} {Ω : Fin m → Type*} [∀ i, Fintype (Ω i)] [∀ i, DecidableEq (Ω i)]
  {μ : ∀ i, Ω i → ℝ}

/-- A branch indicator uses no newly introduced seed. Each decoded block
may depend on all the other levels, but on only one seed from this level.
No injectivity or positivity of the grouped law is needed for this lift. -/
theorem lift_truncation {Γ : Fin p → Type*} [∀ j, Fintype (Γ j)] [∀ j, DecidableEq (Γ j)]
    (hμ0 : ∀ i ω, 0 ≤ μ i ω) (hμ1 : ∀ i, ∑ ω, μ i ω = 1)
    (S : Finset (Fin m)) (k : ℕ) (seed : Fin p → Fin m)
    (gate : (∀ i, Ω i) → ℝ) (hg : DependsOn (univ \ S) gate)
    (X : (∀ i, Ω i) → ∀ j, Γ j)
    (hX : ∀ x y, (∀ i ∈ univ \ S, x i = y i) →
      ∀ j, x (seed j) = y (seed j) → X x j = X y j)
    (ν : ∀ j, Γ j → ℝ) (F : (∀ j, Γ j) → ℝ) :
    Silent μ (over S k) (fun x => gate x * anovaTrunc ν k F (X x)) := by
  let J := univ.filter (fun A : Finset (Fin p) => A.card ≤ k)
  let T := fun A : Finset (Fin p) => (univ \ S) ∪ A.image seed
  let term := fun (A : Finset (Fin p)) x => gate x * anova ν A F (X x)
  refine silent_sum hμ0 hμ1 J S k T term ?_ ?_ _ ?_
  · intro A hA
    have hs : T A ∩ S ⊆ A.image seed := by
      intro i hi
      obtain ⟨ht, hS⟩ := mem_inter.mp hi
      exact (mem_union.mp ht).resolve_left fun h => (mem_sdiff.mp h).2 hS
    exact (card_le_card hs).trans (card_image_le.trans (mem_filter.mp hA).2)
  · intro A _ x y hxy
    have ho : ∀ i ∈ univ \ S, x i = y i := fun i hi => hxy i (mem_union_left _ hi)
    have ha := anova_depends (μ := ν) A F (X x) (X y)
      (fun j hj => hX x y ho j (hxy _ (mem_union_right _ (mem_image_of_mem seed hj))))
    exact congrArg₂ (· * ·) (hg x y ho) ha
  · intro x _
    exact Finset.mul_sum _ _ _

/-- Join branchwise cylinder estimates on the original seed product.
The pushforward identity is unnormalised; null branches are allowed. The
discard charge is on this same product and this same target f. -/
theorem branch_energy {C : Type*} [Fintype C] [DecidableEq C]
    {Γ : C → Fin p → Type*} [∀ c j, Fintype (Γ c j)] [∀ c j, DecidableEq (Γ c j)]
    (hμ0 : ∀ i ω, 0 ≤ μ i ω) (hμ1 : ∀ i, ∑ ω, μ i ω = 1)
    (S : Finset (Fin m)) (k : ℕ) (seed : C → Fin p → Fin m)
    (tag : (∀ i, Ω i) → C) (htag : ∀ x y, (∀ i ∈ univ \ S, x i = y i) → tag x = tag y)
    (X : ∀ c, (∀ i, Ω i) → ∀ j, Γ c j)
    (hX : ∀ c x y, (∀ i ∈ univ \ S, x i = y i) →
      ∀ j, x (seed c j) = y (seed c j) → X c x j = X c y j)
    (ν : ∀ c j, Γ c j → ℝ) (w : C → ℝ) (hw : ∀ c, 0 ≤ w c)
    (hpush : ∀ c (F : (∀ j, Γ c j) → ℝ),
      ∑ x ∈ univ.filter (fun x => tag x = c), pmass μ x * F (X c x) =
        w c * ∑ y, pmass (ν c) y * F y)
    (f : (∀ i, Ω i) → ℝ) (r : ∀ c, (∀ j, Γ c j) → ℝ)
    (e : C → ℝ) (d : ℝ)
    (hg : ∀ c, ∃ g : (∀ j, Γ c j) → ℝ,
      ∑ y, pmass (ν c) y * (r c y - anovaTrunc (ν c) k g y)^2 ≤ e c)
    (hd : ∑ x, pmass μ x * (f x - r (tag x) (X (tag x) x))^2 ≤ d) :
    ∑ A ∈ over S k, energy μ f A ≤ 2*d + 2*∑ c, w c * e c := by
  let g := fun c => Classical.choose (hg c)
  let a := fun c => anovaTrunc (ν c) k (g c)
  let R := fun x => r (tag x) (X (tag x) x)
  let G := fun x => a (tag x) (X (tag x) x)
  let gate := fun c x => if tag x = c then (1 : ℝ) else 0
  let part := fun c x => gate c x * a c (X c x)
  have hp (c : C) : Silent μ (over S k) (part c) := by
    refine lift_truncation hμ0 hμ1 S k (seed c) (gate c) ?_ (X c) (hX c) (ν c) (g c)
    intro x y h
    simp only [gate, htag x y h]
  have silent : Silent μ (over S k) G := by
    intro A hA x hx
    have he : G = fun y => ∑ c, part c y := by
      funext y
      simp [part, gate, G, ite_mul]
    rw [he, anova_eq_sum_anovaKernel]
    simp only [Finset.mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun c _ => ?_
    rw [← anova_eq_sum_anovaKernel]
    exact hp c A hA x hx
  have err : ∑ x, pmass μ x * (R x - G x)^2 ≤ ∑ c, w c * e c := by
    rw [← Finset.sum_fiberwise univ tag]
    refine sum_le_sum fun c _ => ?_
    calc
      _ = ∑ x ∈ univ.filter (fun x => tag x = c), pmass μ x *
          (r c (X c x) - a c (X c x))^2 := by
        refine sum_congr rfl fun x hx => ?_
        have hxc : tag x = c := (mem_filter.mp hx).2
        exact congrArg (fun z => pmass μ x * (r z (X z x) - a z (X z x))^2) hxc
      _ = _ := hpush c (fun y => (r c y - a c y)^2)
      _ ≤ w c * e c := mul_le_mul_of_nonneg_left (Classical.choose_spec (hg c)) (hw c)
  refine (energy_le_witness hμ0 hμ1 _ _ _ silent).trans ?_
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 2))
    (mul_le_mul_of_nonneg_left err (by norm_num : (0 : ℝ) ≤ 2)))
  rw [Finset.mul_sum, Finset.mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  change pmass μ x * (f x - G x)^2 ≤
    2 * (pmass μ x * (f x - R x)^2) + 2 * (pmass μ x * (R x - G x)^2)
  rw [mul_left_comm (2 : ℝ), mul_left_comm (2 : ℝ) (pmass μ x), ← mul_add]
  exact mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (f x - 2 * R x + G x)])
    (pmass_nonneg hμ0 x)

end CriticalCounting.ForecastLayers

