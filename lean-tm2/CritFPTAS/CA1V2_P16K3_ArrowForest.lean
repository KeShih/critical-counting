import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Summing the branches entering a fixed set of records

Peel the entire first generation at once. The remaining family is
attached to those children. This counts unordered sets directly and
allows any further restrictions on the admissible family.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ArrowForest
open Finset
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 450000
variable {α : Type*} [DecidableEq α] (D : Finset α) (R : α → α → Prop)

/-- Every nonempty group of remaining vertices has an arrow leaving
the group for the roots or for another remaining vertex. -/
def Attached (S U : Finset α) : Prop :=
  ∀ T ⊆ U, T.Nonempty → ∃ x ∈ T, ∃ y, (y ∈ S ∨ y ∈ U \ T) ∧ R x y

private def children (S : Finset α) : Finset α :=
  D.filter fun x => ∃ y ∈ S, R x y

private theorem first_layer {S U : Finset α} (hU : U ⊆ D) (h : Attached R S U) :
    let B := U ∩ children D R S
    Attached R B (U \ B) ∧ (U.Nonempty → B.Nonempty) := by
  let B := U ∩ children D R S
  have pick {x y : α} (hx : x ∈ U) (hy : y ∈ S) (he : R x y) : x ∈ B :=
    mem_inter.mpr ⟨hx, mem_filter.mpr ⟨hU hx, y, hy, he⟩⟩
  constructor
  · intro T hT hn
    obtain ⟨x, hx, y, hy, hxy⟩ := h T (hT.trans sdiff_subset) hn
    refine ⟨x, hx, y, ?_, hxy⟩
    rcases hy with hs | hr
    · obtain ⟨hu, hb⟩ := mem_sdiff.mp (hT hx)
      exact (hb (pick hu hs hxy)).elim
    · by_cases hB : y ∈ B
      · exact Or.inl hB
      · obtain ⟨hyU, hyT⟩ := mem_sdiff.mp hr
        exact Or.inr (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hyU,hB⟩,hyT⟩)
  · intro hn
    obtain ⟨x, hx, y, hy, hxy⟩ := h U Subset.rfl hn
    exact ⟨x, pick hx (hy.resolve_right (by simp)) hxy⟩

variable (w a : α → ℝ)

omit [DecidableEq α] in
private theorem generation_bound (hw : ∀ x ∈ D, 0 ≤ w x)
    (hload : ∀ y, ∑ x ∈ D.filter (fun x => R x y), w x * Real.exp (a x) ≤ a y)
    (S : Finset α) :
    ∑ B ∈ (children D R S).powerset, ∏ x ∈ B, w x * Real.exp (a x) ≤
      Real.exp (∑ y ∈ S, a y) := by
  let b (x : α) := w x * Real.exp (a x)
  have hb (x : α) (hx : x ∈ D) : 0 ≤ b x := mul_nonneg (hw x hx) (Real.exp_pos _).le
  have hs : ∑ x ∈ children D R S, b x ≤ ∑ y ∈ S, a y := by
    refine le_trans ?_ (sum_le_sum (s := S) (fun y _ => hload y))
    unfold children
    simp_rw [sum_filter]
    rw [sum_comm (s := S)]
    refine sum_le_sum fun x hx => ?_
    have hn (y : α) (_ : y ∈ S) : 0 ≤ if R x y then b x else 0 := by
      split
      · exact hb x hx
      · exact le_rfl
    split_ifs with he
    · obtain ⟨y,hy,hxy⟩ := he
      exact (if_pos hxy : (if R x y then b x else 0) = b x).symm.le.trans
        (single_le_sum hn hy)
    · exact sum_nonneg hn
  rw [← prod_one_add]
  refine (prod_le_prod₀ (fun x hx => add_nonneg zero_le_one (hb x (mem_filter.mp hx).1))
    (fun x _ => (add_comm 1 (b x)).le.trans (Real.add_one_le_exp (b x)))).trans ?_
  rw [← Real.exp_sum]
  exact Real.exp_le_exp.mpr hs

/-- A bound on the weighted sum of all finite families entering S.
The finite menu D only needs to contain the vertices outside the roots. -/
theorem attached_sum (S : Finset α) (H : Finset (Finset α))
    (hw : ∀ x ∈ D, 0 ≤ w x)
    (hload : ∀ y, ∑ x ∈ D.filter (fun x => R x y), w x * Real.exp (a x) ≤ a y)
    (hH : ∀ U ∈ H, U ⊆ D ∧ Attached R S U) :
    ∑ U ∈ H, ∏ x ∈ U, w x ≤ Real.exp (∑ y ∈ S, a y) := by
  suffices h : ∀ (n : ℕ) (T : Finset α) (G : Finset (Finset α)),
      (∀ U ∈ G, U ⊆ D ∧ Attached R T U ∧ U.card ≤ n) →
      ∑ U ∈ G, ∏ x ∈ U, w x ≤ Real.exp (∑ y ∈ T, a y) from
    h D.card S H fun U hU =>
      ⟨(hH U hU).1, (hH U hU).2, card_le_card (hH U hU).1⟩
  intro n
  induction n with
  | zero =>
    intro T G hG
    have ha (y : α) : 0 ≤ a y :=
      le_trans (sum_nonneg fun x hx =>
        mul_nonneg (hw x (mem_filter.mp hx).1) (Real.exp_pos _).le) (hload y)
    have hs : G ⊆ {∅} := fun U hU =>
      mem_singleton.mpr (card_eq_zero.mp (Nat.eq_zero_of_le_zero (hG U hU).2.2))
    refine (sum_le_sum_of_subset_of_nonneg hs ?_).trans ?_
    · intro U hU _
      rw [mem_singleton.mp hU, prod_empty]
      exact zero_le_one
    · rw [sum_singleton, prod_empty]
      exact Real.one_le_exp_iff.mpr (sum_nonneg fun y _ => ha y)
  | succ n ih =>
    intro T G hG
    let first (U : Finset α) := U ∩ children D R T
    have hfirst : ∀ U ∈ G, first U ∈ (children D R T).powerset :=
      fun _ _ => mem_powerset.mpr inter_subset_right
    rw [← sum_fiberwise_of_maps_to (g := first) hfirst]
    refine le_trans ?_ (generation_bound D R w a hw hload T)
    refine sum_le_sum fun B hB => ?_
    let F := G.filter fun U => first U = B
    have hb : B ⊆ D := (mem_powerset.mp hB).trans (filter_subset _ _)
    have hsub (U : Finset α) (hU : U ∈ F) : B ⊆ U := by
      rw [← (mem_filter.mp hU).2]
      exact inter_subset_left
    have hinj : Set.InjOn (fun U : Finset α => U \ B) (↑F : Set (Finset α)) := by
      intro U hU V hV he
      exact (sdiff_union_of_subset (hsub U hU)).symm.trans
        ((congrArg (· ∪ B) he).trans (sdiff_union_of_subset (hsub V hV)))
    have hrest : ∑ V ∈ F.image (fun U => U \ B), ∏ x ∈ V, w x ≤
        Real.exp (∑ y ∈ B, a y) := by
      apply ih
      intro V hV
      obtain ⟨U,hU,rfl⟩ := mem_image.mp hV
      obtain ⟨hu,hat,hcard⟩ := hG U (mem_filter.mp hU).1
      have hstep : Attached R B (U \ B) ∧ (U.Nonempty → B.Nonempty) := by
        rw [← (mem_filter.mp hU).2]
        exact first_layer D R hu hat
      refine ⟨sdiff_subset.trans hu, hstep.1, ?_⟩
      rcases U.eq_empty_or_nonempty with h | h
      · simp [h]
      · have := card_pos.mpr (hstep.2 h)
        have := card_sdiff_add_card_eq_card (hsub U hU)
        omega
    rw [sum_image hinj] at hrest
    rw [prod_mul_distrib, ← Real.exp_sum, mul_comm]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hrest (prod_nonneg fun x hx => hw x (hb hx)))
    rw [sum_mul]
    refine (sum_congr rfl fun U hU => ?_).le
    exact (prod_sdiff (hsub U hU)).symm

end CritFPTAS.CA1V2J.P16.P16K3.ArrowForest
