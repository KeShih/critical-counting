import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D13
import CritFPTAS.AHPacket
import CritFPTAS.KIDN_phase_cont_moment

/-!
# CA-1 v2, P22. Typed collisions and descriptor phases

Work on lists up to integration. Repeating a physical identifier, even
in different components or different trials, produces a higher moment.
A late request needs a conjugate factor at its own descriptor.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22
open Finset MeasureTheory AH ReadoutAsm CA2 SC.Phi D7
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

variable {d : ℕ} (L : Plan d) (p : Par) (x : Instc d)

private lemma prod_counts {ι : Type} [Fintype ι] [DecidableEq ι] [BEq ι] [LawfulBEq ι]
    (xs : List ι) (f : ι → ℂ) : (xs.map f).prod = ∏ i, f i ^ xs.count i := by
  rw [prod_list_map_count]
  trans ∏ i ∈ xs.toFinset, f i ^ xs.count i
  · congr!
  exact prod_subset (subset_univ _) fun i _ hi => by
    rw [List.count_eq_zero.mpr (fun h => hi (List.mem_toFinset.mpr h)),pow_zero]

open Classical in
private lemma all_test {ι : Type} [Fintype ι] (r : ι → Prop) [DecidablePred r] :
    (∏ i, if r i then (1 : ℂ) else 0) = if ∀ i, r i then 1 else 0 := by
  by_cases hr : ∀ i, r i
  · simp [hr]
  · rw [if_neg hr]
    obtain ⟨i,hi⟩ := not_forall.mp hr
    exact prod_eq_zero (mem_univ i) (if_neg hi)

section Collision
attribute [local instance 2000] instBEqOfDecidableEq

open Classical in
theorem collision_list (xs : List (Identifier L p x))
    (h : ∀ i, xs.count i ≤ occurrences L p x) :
    (∫ y, (xs.map fun i => wV (occurrences L p x) (y i)).prod ∂collisionLaw L p x) =
      if xs.Nodup then 1 else 0 := by
  have hw := RD4L.w_law (occurrences L p x)
  have := discrete_prob _ hw.1 hw.2.1
  have cnt (y : Collisions L p x) := prod_counts xs (fun i => wV (occurrences L p x) (y i))
  simp only [cnt,collisionLaw]
  refine (integral_fintype_prod_eq_prod (E := fun _ => Fin (wK (occurrences L p x)))
    (μ := fun _ => discrete (wP (occurrences L p x)))
    (fun (i : Identifier L p x) k => wV (occurrences L p x) k ^ xs.count i)).trans ?_
  simp only [fun i => collision_moment (h i), all_test, List.nodup_iff_count_le_one]

end Collision

private theorem phase_plain {n : ℕ} (hn : n ≤ occurrences L p x) :
    (∫ k, unitRoot (order L p x) k ^ n ∂uniform (order L p x)) =
      if n = 0 then 1 else 0 := by
  have hl : n < order L p x := by unfold order; omega
  have hp : 0 < order L p x := by omega
  have := uniform_prob hp
  by_cases he : n = 0
  · simp [he]
  have hd : ¬order L p x ∣ n := fun h => hl.not_ge (Nat.le_of_dvd (by omega) h)
  rw [if_neg he,uniform,integral_discrete _ (fun _ => by positivity), ← mul_sum,
    sum_unitRoot_pow hp.ne',if_neg hd,mul_zero]

private theorem phase_test (S : Finset (Descriptor L p x)) (i : Descriptor L p x)
    {n : ℕ} (hn : n ≤ occurrences L p x) :
    (∫ k, unitRoot (order L p x) k ^ n *
      (if i ∈ S then 1 + (starRingEnd ℂ) (unitRoot (order L p x) k) else 1)
      ∂uniform (order L p x)) = if n ≤ 1 ∧ (0 < n → i ∈ S) then 1 else 0 := by
  by_cases hi : i ∈ S
  · simp only [hi,if_true,phase_moment L p x hn,imp_true_iff,and_true]
  · simp only [if_neg hi,mul_one,phase_plain L p x hn]
    by_cases he : n = 0
    · simp [he]
    · simp [he, hi, Nat.pos_of_ne_zero he]

open Classical in
theorem phase_list (S : Finset (Descriptor L p x)) (xs : List (Descriptor L p x))
    (h : ∀ i, xs.count i ≤ occurrences L p x) :
    (∫ y, (xs.map fun i => unitRoot (order L p x) (y i)).prod *
      (∏ i ∈ S, (1 + (starRingEnd ℂ) (unitRoot (order L p x) (y i)))) ∂phaseLaw L p x) =
      if xs.Nodup ∧ xs.toFinset ⊆ S then 1 else 0 := by
  have := uniform_prob (show 0 < order L p x from Nat.succ_pos _)
  let g := fun (i : Descriptor L p x) (k : Fin (order L p x)) =>
    unitRoot (order L p x) k ^ xs.count i *
      (if i ∈ S then 1 + (starRingEnd ℂ) (unitRoot (order L p x) k) else 1)
  have he (y : Phases L p x) :
      (xs.map fun i => unitRoot (order L p x) (y i)).prod *
      (∏ i ∈ S, (1 + (starRingEnd ℂ) (unitRoot (order L p x) (y i)))) =
        ∏ i, g i (y i) := by
    rw [prod_counts]
    simp only [g,prod_mul_distrib,prod_ite_mem,univ_inter]
  have hc : (∀ i, xs.count i ≤ 1 ∧ (0 < xs.count i → i ∈ S)) ↔
      xs.Nodup ∧ xs.toFinset ⊆ S := by
    simp only [forall_and,List.nodup_iff_count_le_one,List.count_pos_iff,
      Finset.subset_iff,List.mem_toFinset]
  simp only [he,phaseLaw]
  rw [integral_fintype_prod_eq_prod (E := fun _ => Fin (order L p x)) g]
  simp only [g,fun i => phase_test L p x S i (h i), all_test,hc]

/-- Counting one identifier per piece. Applying this to a list of
simultaneous strings does not require cross-string disjointness. -/
theorem count_pieces {ι : Type} [BEq ι] [LawfulBEq ι] (xs : List (List ι))
    (hn : ∀ s ∈ xs, s.Nodup) (i : ι) : xs.flatten.count i ≤ xs.length := by
  induction xs with
  | nil => simp
  | cons s xs ih =>
    simp only [List.flatten_cons,List.count_append,List.length_cons]
    have h₁ := List.nodup_iff_count_le_one.mp (hn s List.mem_cons_self) i
    have h₂ := ih (fun a ha => hn a (List.mem_cons_of_mem s ha))
    omega

end CritFPTAS.CA1V2J.P22
end
