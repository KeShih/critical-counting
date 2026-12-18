import CriticalCounting.Walks.Prop31.Top.Alg
import CriticalCounting.Walks.Prop31.Top.Dyadic

/-!
# Walks/Prop31/Top/Error: the error of keeping few active intervals per scale

Paper: *Critical Ising and hard-core counting by compressing walks* (December 2026), §4,
paragraph "The projections" (`paper/critical-counting-walks.tex`, l. 379):

> Hence it suffices to bound by `e^{−5L}` the squared mass with more than `P` active intervals at
> any one scale. The intersection then loses at most `O(L)e^{−5L}` in squared norm and keeps
> `O(LP)` positions.

## Formalization

For any commuting family `F` indexed by `ℕ × ℕ` (the dyadic intervals), the approximant keeps
the components whose active set `A ⊆ ivs t` has at most `Pa` intervals at every scale
(`adm t Pa`).  `nsq_err_le`: the squared error is at most the sum over the scales `m` of the
squared mass, in the one-scale decomposition at scale `m`, of the components with more than `Pa`
active intervals.  (The components of the simultaneous decomposition with prescribed active set
`B` at scale `m` sum to the one-scale component: `CommFam.sum_comp_inter`.)
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace CriticalCounting.Walks.Prop31.Top

open Finset

/-- At most `Pa` active intervals at every scale. -/
def AdmP (t Pa : ℕ) (A : Finset (ℕ × ℕ)) : Prop :=
  ∀ m ∈ Icc 1 (nsc t), #(A.filter fun i => i.1 = m) ≤ Pa

instance (t Pa : ℕ) : DecidablePred (AdmP t Pa) := fun A => by unfold AdmP; infer_instance

/-- The admissible active sets: at most `Pa` active intervals at every scale. -/
def adm (t Pa : ℕ) : Finset (Finset (ℕ × ℕ)) := (ivs t).powerset.filter (AdmP t Pa)

lemma adm_subset (t Pa : ℕ) : adm t Pa ⊆ (ivs t).powerset := filter_subset _ _

open scoped IsMulCommutative

namespace CommFam

variable {Ω : Type*} [Fintype Ω] (F : CommFam (ℕ × ℕ) Ω)

/-- One scale inside the simultaneous decomposition: the components with more than `Pa` active
intervals at scale `m` sum to the one-scale components with more than `Pa` active intervals. -/
theorem sum_act_tail (t m Pa : ℕ) (g : Ω → ℂ) :
    ∑ A ∈ (ivs t).powerset.filter (fun A => Pa < #(A ∩ scale t m)), F.act (F.comp (ivs t) A) g
      = ∑ B ∈ (scale t m).powerset.filter (fun B => Pa < #B),
          F.act (F.comp (scale t m) B) g := by
  have hJ : scale t m ⊆ ivs t := scale_subset t m
  have hmaps : ∀ A ∈ (ivs t).powerset.filter (fun A => Pa < #(A ∩ scale t m)),
      A ∩ scale t m ∈ (scale t m).powerset.filter (fun B => Pa < #B) := by
    intro A hA
    rw [mem_filter] at hA ⊢
    exact ⟨mem_powerset.2 inter_subset_right, hA.2⟩
  rw [← sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun B hB => ?_
  rw [mem_filter, mem_powerset] at hB
  rw [← sum_comp_inter hJ hB.1, act_sum]
  refine sum_congr ?_ fun _ _ => rfl
  ext A
  simp only [mem_filter, mem_powerset]
  constructor
  · rintro ⟨⟨h1, _⟩, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩; exact ⟨⟨h1, by rw [h3]; exact hB.2⟩, h3⟩

/-- **The truncation error.** -/
theorem nsq_err_le (t Pa : ℕ) (g : Ω → ℂ) :
    nsq (g - ∑ A ∈ adm t Pa, F.act (F.comp (ivs t) A) g) ≤
      ∑ m ∈ Icc 1 (nsc t), ∑ B ∈ (scale t m).powerset.filter (fun B => Pa < #B),
        nsq (F.act (F.comp (scale t m) B) g) := by
  set x : Finset (ℕ × ℕ) → ℝ := fun A => nsq (F.act (F.comp (ivs t) A) g) with hx
  have hx0 : ∀ A, 0 ≤ x A := fun A => nsq_nonneg _
  set nadm := (ivs t).powerset.filter (fun A => ¬ AdmP t Pa A) with hnadm
  have hsplit : g - ∑ A ∈ adm t Pa, F.act (F.comp (ivs t) A) g
      = ∑ A ∈ nadm, F.act (F.comp (ivs t) A) g := by
    have h := sum_filter_add_sum_filter_not (ivs t).powerset (AdmP t Pa)
      (fun A => F.act (F.comp (ivs t) A) g)
    rw [sum_act_comp] at h
    exact sub_eq_of_eq_add' h.symm
  rw [hsplit, nsq_sum_comp nadm (filter_subset _ _) g]
  calc ∑ A ∈ nadm, x A
      ≤ ∑ A ∈ nadm, ∑ m ∈ Icc 1 (nsc t), (if Pa < #(A ∩ scale t m) then x A else 0) := by
        apply sum_le_sum
        intro A hA
        rw [hnadm, mem_filter] at hA
        obtain ⟨hApow, hnot⟩ := hA
        unfold AdmP at hnot
        push Not at hnot
        obtain ⟨m, hm, hlt⟩ := hnot
        have hA' : A ⊆ ivs t := mem_powerset.1 hApow
        rw [filter_scale_eq hA'] at hlt
        calc x A = (if Pa < #(A ∩ scale t m) then x A else 0) := by rw [if_pos hlt]
          _ ≤ _ := single_le_sum (f := fun m => if Pa < #(A ∩ scale t m) then x A else 0)
              (fun m _ => by split_ifs; exacts [hx0 A, le_rfl]) hm
    _ ≤ ∑ A ∈ (ivs t).powerset,
          ∑ m ∈ Icc 1 (nsc t), (if Pa < #(A ∩ scale t m) then x A else 0) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun A _ _ =>
          sum_nonneg fun m _ => by split_ifs; exacts [hx0 A, le_rfl]
    _ = ∑ m ∈ Icc 1 (nsc t), ∑ A ∈ (ivs t).powerset,
          (if Pa < #(A ∩ scale t m) then x A else 0) := sum_comm
    _ = ∑ m ∈ Icc 1 (nsc t), ∑ A ∈ (ivs t).powerset.filter (fun A => Pa < #(A ∩ scale t m)),
          x A := by simp_rw [sum_filter]
    _ = _ := by
        refine sum_congr rfl fun m _ => ?_
        rw [hx, ← nsq_sum_comp _ (filter_subset _ _) g, sum_act_tail,
          nsq_sum_comp _ (filter_subset _ _) g]

end CommFam

end CriticalCounting.Walks.Prop31.Top
