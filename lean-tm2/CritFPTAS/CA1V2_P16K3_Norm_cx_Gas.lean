import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P16K2_P3bDS_cx
import CritFPTAS.CA1V2_P16K_v2_cx_Markers
import CritFPTAS.CA1V2_P16K2_P4cS_cx

/-!
# Optional gas with normalized error components

Split on the nonpredictable components in the actual disjoint-support sum.
Only predictable terms enter the B20 square. For the other terms, discount
the price of their occupied sites before summing the absolute values.
The restoration costs one copy of the sum of the site prices.
See placement.md:27–45 and combination.md:32–50.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3
open Finset MeasureTheory AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K P16K2 P16K2S
open Classical altAgy altAgy.W2 P16K.P3acx

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

namespace NormCX

namespace Split
open SCCube V2CX.Markers
variable {ι γ : Type} [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ]
  (F : γ → Finset ι) (hne : ∀ c, (F c).Nonempty) (P : Finset γ)
  (b : γ → ℂ) (R : γ → ℝ) (δ : ℝ)
local notation "S₀" => (V2CX.Markers.sys F hne)

/-- B20 applied only to the predictable list. -/
theorem restricted (hb : ∀ c, ‖b c‖ ≤ R c) (hδ : 0 < δ)
    (X : Finset ι) (L : Finset γ) (hs : L ⊆ P)
    (hl : ∀ c ∈ P, c ∉ L → (F c ∩ X).Nonempty) :
    ‖(S₀).partSum b L‖ ≤ Real.exp ((∑ c ∈ P, b c).re +
      b20C δ * (S₀).Qsum δ R P + δ * X.card) := by
  let a := fun c => if c ∈ P then b c else 0
  let r := fun c => if c ∈ P then R c else 0
  let D := P \ L
  have he : (S₀).partSum b L = (S₀).partSum a (univ \ D) := by
    unfold PlacementSys.partSum
    have hi : L.powerset.filter (S₀).Allowed ⊆ (univ \ D).powerset.filter (S₀).Allowed := by
      intro A hA
      obtain ⟨ht,ha⟩ := mem_filter.mp hA
      exact mem_filter.mpr ⟨mem_powerset.mpr fun c hc =>
        mem_sdiff.mpr ⟨mem_univ _, fun hh => (mem_sdiff.mp hh).2 (mem_powerset.mp ht hc)⟩, ha⟩
    refine (sum_congr rfl (fun A hA => prod_congr rfl fun c hc =>
      (if_pos (hs (mem_powerset.mp (mem_filter.mp hA).1 hc)) : a c = b c).symm)).trans
      (sum_subset hi ?_)
    intro A hA ha
    have hsub : ¬ A ⊆ L := fun h => ha (mem_filter.mpr
      ⟨mem_powerset.mpr h, (mem_filter.mp hA).2⟩)
    obtain ⟨c,hc,hn⟩ := not_subset.mp hsub
    have hcd := (mem_sdiff.mp (mem_powerset.mp (mem_filter.mp hA).1 hc)).2
    exact prod_eq_zero hc (if_neg (fun hp => hcd (mem_sdiff.mpr ⟨hp,hn⟩)))
  have hq : (S₀).Qsum δ r univ = (S₀).Qsum δ R P := by
    refine sum_congr rfl fun i _ => congrArg (· ^ 2) ?_
    unfold PlacementSys.load PlacementSys.vw
    simp only [r, mul_ite, mul_zero, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext c
    simp only [mem_filter, mem_univ, true_and, and_comm]
  have ha : (∑ c, a c) = ∑ c ∈ P, b c := by simp [a]
  have hm : ∀ c, ‖a c‖ ≤ r c := by
    intro c
    by_cases hc : c ∈ P
    · simpa only [a,r,if_pos hc] using hb c
    · simp [a,r,hc]
  have ht := (S₀).b20 a r hm δ hδ X D fun c hc =>
    hl c (mem_sdiff.mp hc).1 (mem_sdiff.mp hc).2
  rw [he, ← ha, ← hq]
  exact ht

/-- Each nonpredictable component carries the support tilt and its own discount. -/
def discounted (H : ι → ℝ) (c : γ) :=
  Real.exp (-(∑ i ∈ F c, H i)) * (Real.exp (δ * (F c).card) * R c)

omit [Fintype ι] [DecidableEq ι] [Fintype γ] [DecidableEq γ] in
theorem discounted_nn (hr : ∀ c, 0 ≤ R c) (H : ι → ℝ) (c : γ) :
    0 ≤ discounted F R δ H c :=
  mul_nonneg (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (hr _))

/-- Split at the first-power terms before discarding any compatibility. -/
theorem split_core (hb : ∀ c, ‖b c‖ ≤ R c) (hδ : 0 < δ)
    (H : ι → ℝ) (hH : ∀ i, 0 ≤ H i) (Y : Finset ι) (a : ℝ)
    (hA : ∑ A ∈ (univ \ P).powerset.filter (S₀).Allowed,
      ∏ c ∈ A, discounted F R δ H c ≤ Real.exp a) :
    ‖(S₀).partSum b (univ \ (univ.filter fun c => (F c ∩ Y).Nonempty))‖ ≤
      Real.exp ((∑ c ∈ P, b c).re + b20C δ * (S₀).Qsum δ R P + (∑ i, H i) +
        a) * Real.exp (δ * Y.card) := by
  let L := univ \ (univ.filter fun c => (F c ∩ Y).Nonempty)
  let B := univ \ P
  let J (A : Finset γ) := (L \ B).filter fun c => ∀ d ∈ A, ¬ (S₀).conflict c d
  let E := (∑ c ∈ P, b c).re + b20C δ * (S₀).Qsum δ R P + δ * Y.card
  let W := fun c => Real.exp (δ * (F c).card) * R c
  let V := discounted F R δ H
  have hr (c : γ) := (norm_nonneg _).trans (hb c)
  have hw (c : γ) : 0 ≤ W c := mul_nonneg (Real.exp_pos _).le (hr c)
  have hv (c : γ) : 0 ≤ V c := discounted_nn F R δ hr H c
  have hJ (A : Finset γ) : ‖(S₀).partSum b (J A)‖ ≤
      Real.exp (E + δ * ∑ c ∈ A, ((F c).card : ℝ)) := by
    have hs : J A ⊆ P := by
      intro c hc
      by_contra h
      exact (mem_sdiff.mp (mem_filter.mp hc).1).2 (mem_sdiff.mpr ⟨mem_univ _,h⟩)
    refine (restricted F hne P b R δ hb hδ (Y ∪ A.biUnion F) (J A) hs ?_).trans
      (Real.exp_le_exp.mpr ?_)
    · intro c hc hn
      by_contra hf
      apply hn
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, ?_⟩,
        fun he => (mem_sdiff.mp he).2 hc⟩,?_⟩
      · intro he
        obtain ⟨i,hi⟩ := (mem_filter.mp he).2
        exact hf ⟨i, mem_inter.mpr ⟨(mem_inter.mp hi).1, mem_union_left _ (mem_inter.mp hi).2⟩⟩
      · rintro d hd ⟨i,hi⟩
        exact hf ⟨i, mem_inter.mpr ⟨(mem_inter.mp hi).1,
          mem_union_right _ (mem_biUnion.mpr ⟨d,hd,(mem_inter.mp hi).2⟩)⟩⟩
    · unfold E
      rw [add_assoc _ (δ * _), ← mul_add]
      refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hδ.le)
      exact_mod_cast (card_union_le Y (A.biUnion F)).trans (Nat.add_le_add_left card_biUnion_le _)
  have hh (A : Finset γ) (ha : (S₀).Allowed A) :
      ‖(∏ c ∈ A, b c) * (S₀).partSum b (J A)‖ ≤
        Real.exp (E + ∑ i, H i) * ∏ c ∈ A, V c := by
    have hdj : (A : Set γ).PairwiseDisjoint F := by
      intro c hc d hd hcd
      exact disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp (ha c hc d hd hcd))
    have he : (∏ c ∈ A, W c) ≤ Real.exp (∑ i, H i) * ∏ c ∈ A, V c := by
      have hj := SitePayment.pay_once A F W hw H hH hdj
      rwa [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at hj
    rw [norm_mul, Complex.norm_prod, Real.exp_add, mul_assoc]
    refine (mul_le_mul (prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun c _ => hb c))
      (hJ A) (norm_nonneg _) (prod_nonneg fun c _ => hr c)).trans ?_
    rw [Real.exp_add, Finset.mul_sum, Real.exp_sum, mul_left_comm, mul_comm (∏ c ∈ A, R c),
      ← prod_mul_distrib]
    exact mul_le_mul_of_nonneg_left he (Real.exp_pos _).le
  have hsub : (L ∩ B).powerset.filter (S₀).Allowed ⊆ B.powerset.filter (S₀).Allowed := by
    intro A hA
    obtain ⟨ht,ha⟩ := mem_filter.mp hA
    exact mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp ht).trans inter_subset_right),ha⟩
  have hs : ∑ A ∈ (L ∩ B).powerset.filter (S₀).Allowed, ∏ c ∈ A, V c ≤ Real.exp a :=
    (sum_le_sum_of_subset_of_nonneg hsub (fun A _ _ => prod_nonneg fun c _ => hv c)).trans hA
  rw [(S₀).partSum_split b L B]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun A ha =>
    hh A (mem_filter.mp ha).2).trans ?_)
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hs (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add, ← Real.exp_add]
  unfold E
  congr 1
  ring

/-- Split at the first-power terms before discarding any compatibility. -/
theorem split_bound (hb : ∀ c, ‖b c‖ ≤ R c) (hδ : 0 < δ)
    (H : ι → ℝ) (hH : ∀ i, 0 ≤ H i) (Y : Finset ι) :
    ‖(S₀).partSum b (univ \ (univ.filter fun c => (F c ∩ Y).Nonempty))‖ ≤
      Real.exp ((∑ c ∈ P, b c).re + b20C δ * (S₀).Qsum δ R P + (∑ i, H i) +
        ∑ c ∈ univ \ P, Real.log (1 + discounted F R δ H c)) * Real.exp (δ * Y.card) := by
  have hv := discounted_nn F R δ (fun c => (norm_nonneg _).trans (hb c)) H
  apply split_core F hne P b R δ hb hδ H hH Y
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
    (fun A _ _ => prod_nonneg fun c _ => hv c)).trans_eq ?_
  rw [← Finset.prod_one_add, Real.exp_sum]
  exact prod_congr rfl fun c _ => (Real.exp_log (add_pos_of_pos_of_nonneg one_pos (hv c))).symm

/-- All competing alternatives at one issuer enter a single logarithm. -/
theorem split_grouped (hb : ∀ c, ‖b c‖ ≤ R c) (hδ : 0 < δ)
    (H : ι → ℝ) (hH : ∀ i, 0 ≤ H i) (Y : Finset ι)
    (k : γ → ι) (hk : ∀ c, k c ∈ F c) :
    ‖(S₀).partSum b (univ \ (univ.filter fun c => (F c ∩ Y).Nonempty))‖ ≤
      Real.exp ((∑ c ∈ P, b c).re + b20C δ * (S₀).Qsum δ R P + (∑ i, H i) +
        ∑ i, Real.log (1 + ∑ c ∈ (univ \ P).filter (fun c => k c = i),
          discounted F R δ H c)) * Real.exp (δ * Y.card) := by
  let V := discounted F R δ H
  let W := fun c => if c ∈ P then 0 else V c
  let M := fun _ : γ => (∅ : Finset Unit)
  have hv : ∀ c, 0 ≤ V c := discounted_nn F R δ (fun c => (norm_nonneg _).trans (hb c)) H
  have hw (c) : 0 ≤ W c := ite_nonneg le_rfl (hv _)
  apply split_core F hne P b R δ hb hδ H hH Y
  have hc := Packing.cost_by_site M W hw F k hk
  refine le_trans ?_ (hc.trans_eq ?_)
  · unfold altNamed.Polymer.cost
    have he (A) (hA : A ∈ (univ \ P).powerset.filter (S₀).Allowed) :
        ∏ c ∈ A, V c = ∏ c ∈ A, W c := by
      refine prod_congr rfl fun c hc => ?_
      exact (if_neg (mem_sdiff.mp (mem_powerset.mp (mem_filter.mp hA).1 hc)).2).symm
    refine le_trans (le_of_eq (sum_congr rfl he)) ?_
    apply sum_le_sum_of_subset_of_nonneg _ (fun _ _ _ => prod_nonneg fun c _ => hw c)
    intro A hA
    refine mem_filter.mpr ⟨mem_univ _,?_,by ext i; simp [M]⟩
    intro c hc d hd hcd
    exact ⟨decide_eq_true (disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp
      ((mem_filter.mp hA).2 c hc d hd hcd))), by simp [M]⟩
  · rw [Real.exp_sum]
    refine prod_congr rfl fun i _ => ?_
    rw [Real.exp_log (add_pos_of_pos_of_nonneg one_pos (sum_nonneg fun c _ => hv c))]
    refine congrArg (1 + ·) ?_
    simp only [M, if_true]
    symm
    have hs : (univ \ P).filter (fun c => k c = i) ⊆ univ.filter (fun c => k c = i) :=
      fun c hc => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hc).2⟩
    refine (sum_congr rfl (g := W) (fun c hc =>
      (if_neg (mem_sdiff.mp (mem_filter.mp hc).1).2).symm)).trans (sum_subset hs ?_)
    intro c hc hne
    refine if_pos ?_
    by_contra hn
    exact hne (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hn⟩,(mem_filter.mp hc).2⟩)

/-- Express the placement sum in the concrete hard-core representation. -/
theorem dart_sum (Y : Finset ι) :
    DartHardCore.dartPartSum univ F (fun _ => (∅ : Finset PEmpty)) b ∅ (univ \ Y) =
    (S₀).partSum b (univ \ (univ.filter fun c => (F c ∩ Y).Nonempty)) := by
  rw [← part_sum F hne (fun _ => False) (fun _ => 0) b Y]
  simp only [PlacementSys.partSumPoly, PlacementSys.partSum, map_sum, map_prod, restore]

end Split

end NormCX
end CritFPTAS.CA1V2J.P16.P16K3
end
