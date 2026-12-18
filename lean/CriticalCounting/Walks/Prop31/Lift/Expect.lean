import CriticalCounting.Walks.Prop31.Lift.Phi
import CriticalCounting.Walks.Prop31.Anova.Basic

/-!
# Walks Prop 3.1, lane L6: expectations over independent words as sums over assignments

Paper (*Critical Ising and hard-core counting by compressing walks*, §4, Lemma 4.1):
`Σ_{|Q|=R} 𝔼 |∂_Q f_D(∅)|²` with `∂_Q f(T) = Σ_{I ⊆ Q} (−1)^{|Q∖I|} f(T ∪ I)` (eq:mixed).

Blueprint B2 S6.15 (6): "I-41's double sum `Σ_ω Π_j ρ_j(ω_j) |·|²` equals `𝔼_Q |·|²` because the
summand depends only on `ω_Q`", and C8 (word laws restricted to their supports).

## Contents

* `Supp ρ j = {x // ρ_j(x) ≠ 0}` (the value set of word type `j` in `ℋ_s`), `rhoS ρ` its weights.
* `sum_E_mixed`: for product weights `ρ` (L2's `Anova.PW`), erasure maps `W_j` and a vacancy-set
  function `G`,
  `Σ_{|Q| = L} 𝔼_ρ |Σ_{I ⊆ Q} (−1)^{|Q∖I|} G(⋃_{j ∈ I} W_j(ω_j))|²
     = Σ_{a : |T(a)| = L} π(a) |∂_a (G ∘ U)(∅)|²`
  (assignments over the supports).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Finset

namespace CriticalCounting.Walks.Prop31.Lift

open Asg

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ j, Fintype (X j)]
  [∀ j, DecidableEq (X j)]

/-- The support of the law of coordinate `j` (B2 C8). -/
abbrev Supp (ρ : Anova.PW X) (j : ι) : Type := {x : X j // ρ.p j x ≠ 0}

noncomputable instance (ρ : Anova.PW X) (j : ι) : Fintype (Supp ρ j) := by
  classical exact (inferInstance : Fintype {x : X j // ρ.p j x ≠ 0})

instance (ρ : Anova.PW X) (j : ι) : DecidableEq (Supp ρ j) :=
  inferInstanceAs (DecidableEq {x : X j // ρ.p j x ≠ 0})

/-- The (positive) weights on the supports. -/
def rhoS (ρ : Anova.PW X) : ∀ j, Supp ρ j → ℝ := fun j ω => ρ.p j ω.1

lemma rhoS_pos (ρ : Anova.PW X) : ∀ j ω, 0 < rhoS ρ j ω := fun j ω =>
  lt_of_le_of_ne (ρ.nonneg j ω.1) (Ne.symm ω.2)

section Mixed

variable (ρ : Anova.PW X) {V : Type*} [DecidableEq V] (W : ∀ j, X j → Finset V)
  (G : Finset V → ℂ)

/-- The erasure map on the supports. -/
def WS : ∀ j, Supp ρ j → Finset V := fun j ω => W j ω.1

/-- `a` carries the values `ω_j` on `Q`. -/
def Match (Q : Finset ι) (a : Asg (Supp ρ)) (ω : ∀ j, X j) : Prop :=
  ∀ j ∈ Q, (a j).map Subtype.val = some (ω j)

instance (Q : Finset ι) (a : Asg (Supp ρ)) (ω : ∀ j, X j) : Decidable (Match ρ Q a ω) := by
  unfold Match; infer_instance

/-- The mixed difference of `G ∘ U` at an assignment matching `ω` is the paper's
`Σ_{I ⊆ Q} (−1)^{|Q∖I|} G(⋃_{j ∈ I} W_j(ω_j))`. -/
lemma mdiff_eq_of_match {Q : Finset ι} {a : Asg (Supp ρ)} {ω : ∀ j, X j} (ha : supp a = Q)
    (hm : Match ρ Q a ω) :
    mdiff (fun c => G (U (WS ρ W) c)) emp a
      = ∑ I ∈ Q.powerset, (-1 : ℂ) ^ (Q \ I).card * G (I.biUnion fun j => W j (ω j)) := by
  rw [mdiff, ivl_emp, sum_subs, ha]
  refine sum_congr rfl fun I hI => ?_
  have hIQ := mem_powerset.mp hI
  rw [sz_restr (ha ▸ hIQ), sz, ha]
  congr 1
  · rw [card_sdiff_of_subset hIQ]
    have h := card_le_card hIQ
    rw [show Q.card + I.card = (Q.card - I.card) + 2 * I.card by omega, pow_add, pow_mul]
    simp
  · congr 1
    ext v
    simp only [U, mem_biUnion, mem_univ, true_and, restr]
    constructor
    · rintro ⟨j, hj⟩
      by_cases hjI : j ∈ I
      · rw [if_pos hjI] at hj
        have hm' := hm j (hIQ hjI)
        rcases h : a j with _ | ω'
        · rw [h] at hm'; exact (Option.some_ne_none _ hm'.symm).elim
        · rw [h] at hj hm'
          simp only [Option.map_some, Option.some.injEq] at hm'
          change v ∈ W j ω'.1 at hj
          rw [hm'] at hj
          exact ⟨j, hjI, hj⟩
      · rw [if_neg hjI] at hj
        exact absurd hj (Finset.notMem_empty v)
    · rintro ⟨j, hjI, hv⟩
      refine ⟨j, ?_⟩
      rw [if_pos hjI]
      have hm' := hm j (hIQ hjI)
      rcases h : a j with _ | ω'
      · rw [h] at hm'; exact (Option.some_ne_none _ hm'.symm).elim
      · rw [h] at hm'
        simp only [Option.map_some, Option.some.injEq] at hm'
        change v ∈ W j ω'.1
        rw [hm']; exact hv

/-- The weight of the assignments matching `ω`, summed over `ω`, is `π(a)`. -/
lemma sum_wt_match {Q : Finset ι} {a : Asg (Supp ρ)} (ha : supp a = Q) :
    ∑ ω : (∀ j, X j), ρ.wt ω * (if Match ρ Q a ω then 1 else 0) = wt (rhoS ρ) a := by
  have e : ∀ ω : (∀ j, X j), ρ.wt ω * (if Match ρ Q a ω then (1 : ℝ) else 0)
      = ∏ j, (ρ.p j (ω j) * (if (j ∈ Q → (a j).map Subtype.val = some (ω j)) then 1 else 0)) := by
    intro ω
    rw [prod_mul_distrib, Fintype.prod_boole, Anova.PW.wt]
    congr 2
  rw [sum_congr rfl fun ω _ => e ω, ← Fintype.prod_sum (fun j (y : X j) => ρ.p j y *
    (if (j ∈ Q → (a j).map Subtype.val = some y) then (1 : ℝ) else 0)), wt]
  refine prod_congr rfl fun j _ => ?_
  by_cases hj : j ∈ Q
  · have : a j ≠ none := mem_supp.mp (ha ▸ hj)
    obtain ⟨ω', hω'⟩ := Option.ne_none_iff_exists'.mp this
    rw [hω']
    simp only [hj, forall_true_left, Option.map_some, Option.some.injEq, mul_ite, mul_one,
      mul_zero, optW]
    rw [sum_ite_eq]
    simp [rhoS]
  · have : a j = none := not_mem_supp.mp (ha ▸ hj)
    rw [this]
    simp only [hj, false_imp_iff, if_true, mul_one, optW]
    exact ρ.sum_one j

/-- One `Q`: `𝔼_ρ |∂_Q|² = Σ_{T(a) = Q} π(a) |∂_a (G ∘ U)(∅)|²`. -/
lemma E_mixed_Q (Q : Finset ι) :
    ρ.E (fun ω => Complex.normSq
        (∑ I ∈ Q.powerset, (-1 : ℂ) ^ (Q \ I).card * G (I.biUnion fun j => W j (ω j))))
      = ∑ a ∈ univ.filter (fun a : Asg (Supp ρ) => supp a = Q),
          wt (rhoS ρ) a * ‖mdiff (fun c => G (U (WS ρ W) c)) emp a‖ ^ 2 := by
  set Ψ : Asg (Supp ρ) → ℝ := fun a => ‖mdiff (fun c => G (U (WS ρ W) c)) emp a‖ ^ 2
  have key : ∀ ω : (∀ j, X j), ρ.wt ω • Complex.normSq
      (∑ I ∈ Q.powerset, (-1 : ℂ) ^ (Q \ I).card * G (I.biUnion fun j => W j (ω j)))
      = ∑ a ∈ univ.filter (fun a : Asg (Supp ρ) => supp a = Q),
          ρ.wt ω * (if Match ρ Q a ω then Ψ a else 0) := by
    intro ω
    rw [smul_eq_mul]
    by_cases hw : ρ.wt ω = 0
    · simp [hw]
    · have hp : ∀ j, ρ.p j (ω j) ≠ 0 := fun j h => hw (prod_eq_zero (mem_univ j) h)
      set a₀ : Asg (Supp ρ) := fun j => if j ∈ Q then some ⟨ω j, hp j⟩ else none
      have ha₀ : supp a₀ = Q := by
        ext j; rw [mem_supp]; by_cases hj : j ∈ Q <;> simp [a₀, hj]
      have hm₀ : Match ρ Q a₀ ω := fun j hj => by simp [a₀, hj]
      rw [← mul_sum, sum_eq_single a₀]
      · rw [if_pos hm₀]
        show _ = ρ.wt ω * ‖mdiff (fun c => G (U (WS ρ W) c)) emp a₀‖ ^ 2
        rw [mdiff_eq_of_match ρ W G ha₀ hm₀, Complex.sq_norm]
      · intro a ha hne
        rw [if_neg]
        intro hm
        apply hne
        funext j
        simp only [mem_filter, mem_univ, true_and] at ha
        by_cases hj : j ∈ Q
        · have h1 := hm j hj
          have : a j ≠ none := mem_supp.mp (ha ▸ hj)
          obtain ⟨ω', hω'⟩ := Option.ne_none_iff_exists'.mp this
          rw [hω'] at h1 ⊢
          simp only [Option.map_some, Option.some.injEq] at h1
          simp only [a₀, hj, if_true, Option.some.injEq]
          exact Subtype.ext h1
        · have h0 : a j = none := not_mem_supp.mp (by rw [ha]; exact hj)
          rw [h0]; simp [a₀, hj]
      · intro h; exact absurd (by simp [ha₀]) h
  rw [Anova.PW.E, sum_congr rfl fun ω _ => key ω, sum_comm]
  refine sum_congr rfl fun a ha => ?_
  simp only [mem_filter, mem_univ, true_and] at ha
  rw [← sum_wt_match ρ ha, sum_mul]
  refine sum_congr rfl fun ω _ => ?_
  split_ifs <;> ring

/-- **I-41's double sum as a sum over assignments** (B2 S6.15 (6)). -/
theorem sum_E_mixed (L : ℕ) :
    ∑ Q ∈ powersetCard L (univ : Finset ι), ρ.E (fun ω => Complex.normSq
        (∑ I ∈ Q.powerset, (-1 : ℂ) ^ (Q \ I).card * G (I.biUnion fun j => W j (ω j))))
      = ∑ a ∈ univ.filter (fun a : Asg (Supp ρ) => sz a = L),
          wt (rhoS ρ) a * ‖mdiff (fun c => G (U (WS ρ W) c)) emp a‖ ^ 2 := by
  rw [← sum_fiberwise_of_maps_to (g := supp) (t := powersetCard L (univ : Finset ι))]
  · refine sum_congr rfl fun Q hQ => ?_
    rw [E_mixed_Q]
    refine sum_congr ?_ fun _ _ => rfl
    ext a
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro h; refine ⟨?_, h⟩; rw [sz, h]; exact (mem_powersetCard.mp hQ).2
    · intro h; exact h.2
  · intro a ha
    simp only [mem_filter, mem_univ, true_and] at ha
    exact mem_powersetCard.mpr ⟨subset_univ _, ha⟩

end Mixed

end CriticalCounting.Walks.Prop31.Lift
