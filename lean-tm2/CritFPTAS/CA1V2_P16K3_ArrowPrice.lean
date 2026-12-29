import CritFPTAS.CA1V2_P16K3_Arrow
import CritFPTAS.CA1V2_P16K3_IssueGeo
import CritFPTAS.CA1V2_P16K2_P3dartS_cx
import CritFPTAS.CA1V2_P16_alt_agy_OptShort

/-!
# Discounted single-record prices for arrow components

Every optional row is charged at its issuing time. Even if several
targets coincide, these issuing times are distinct. The tilt keeps
output darts. All prices factor over unordered canonical records.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow

open Finset Classical AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K P16K.P3acx P16K2Skeptic.DartCX

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 4096

variable {d m : ℕ}
  (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (H : Fin (x.t + 1) → ℝ)

local notation "L₀" => (plan hd Q ε h)
local notation "Γ₀" => (CutOptComp hd Q ε h p x w)
local notation "δ₀" => (δK hd ε h)
local notation "τ₀" => (D0.tube hd ε h)
local notation "R₀" => (atRadius hd Q ε h p x w η a)
local notation "F₀" => (V2CX.sites hd Q ε h p x w)
local notation "K₀" => (Sum.elim H (fun _ : D8.Dart x => (0 : ℝ)))
local notation "P₀" => (partPrice hd Q ε h p x w η)

/-- All optional rows have an index by IssueGeo.index_geometry. -/
def issuing (e : P7.Entry d) : Fin (x.t + 1) :=
  ((D6.index x e.1 e.2).map IssueGeo.issue).getD 0

def rowDiscount (e : P7.Entry d) : ℝ := Real.exp (-H (issuing x e))

def rowPrice (e : P7.Entry d) : ℝ :=
  ‖unitFixedRow L₀ p x w hd η e‖ * rowDiscount x H e

def factor (u : CanonPart d x.t) : ℝ :=
  τ₀ ^ degTotal u.core.intrinsic * ((P7.ordered x [u.core]).map (rowDiscount x H)).prod

def price (u : CanonPart d x.t) : ℝ := factor hd ε h x H u * P₀ u

local notation "V₀" => (price hd Q ε h p x w η H)

/-- The precise form after moving the discount to each row. -/
theorem price_eq (u : CanonPart d x.t) :
    V₀ u =
      τ₀ ^ degTotal u.core.intrinsic * Real.exp (L₀).K.ν ^ u.core.cost *
        oneOuter hd Q ε h p x w (localPart x u) *
        ((P7.ordered x [u.core]).map (rowPrice hd Q ε h p x w η H)).prod *
        Real.exp (δ₀ * ((sites' L₀ x u.core).card : ℝ)) := by
  have ho : P7.ordered x [localPart x u] = P7.ordered x [u.core] := rfl
  have hs : sites' L₀ x (localPart x u) = sites' L₀ x u.core := rfl
  have hc : (localPart x u).cost = u.core.cost := rfl
  have hr : rowPrice hd Q ε h p x w η H =
      fun e => ‖unitFixedRow L₀ p x w hd η e‖ * rowDiscount x H e := rfl
  simp only [price,factor,partPrice,partBase,D8.zGrade,outerBound,List.map_singleton,
    List.prod_singleton,List.sum_singleton,rowCost_list,hr,List.prod_map_mul,ho,hs,hc]
  ring

/-- On a realizing placement the raw record gives the same local price. -/
theorem price_eq_of_mem (c : Γ₀) {I : Part d x.t} (hI : I ∈ c.1.1.2) :
    V₀ (canonPart L₀ p I) =
      τ₀ ^ degTotal I.intrinsic * Real.exp (L₀).K.ν ^ I.cost *
        oneOuter hd Q ε h p x w I *
        ((P7.ordered x [I]).map (rowPrice hd Q ε h p x w η H)).prod *
        Real.exp (δ₀ * ((sites' L₀ x I).card : ℝ)) := by
  rw [price_eq]
  have ht := local_tags hd Q ε h p x w c hI
  simp only [oneOuter,Outer.demands,Outer.volume,ht]
  rfl

lemma rowPrice_nonneg (e : P7.Entry d) : 0 ≤ rowPrice hd Q ε h p x w η H e :=
  mul_nonneg (norm_nonneg _) (Real.exp_pos _).le

/-- A bound on the complete menu at a fixed issuing time descends
directly to the discounted row price. -/
theorem rowPrice_sum {ι : Type*} (T : Finset ι) (e : ι → P7.Entry d) (v : ι → ℝ)
    (j : Fin (x.t+1)) (hj : ∀ z ∈ T, issuing x (e z) = j)
    (M A : ℝ) (hM : M ≤ Real.exp (H j)) (hA : 0 ≤ A)
    (hb : ∑ z ∈ T, v z * ‖unitFixedRow L₀ p x w hd η (e z)‖ ≤ M * A) :
    ∑ z ∈ T, v z * rowPrice hd Q ε h p x w η H (e z) ≤ A := by
  refine le_trans (b := (∑ z ∈ T, v z * ‖unitFixedRow L₀ p x w hd η (e z)‖) *
    Real.exp (-H j)) (le_of_eq ?_) ?_
  · rw [sum_mul]
    exact sum_congr rfl fun z hz => by rw [rowPrice,rowDiscount,hj z hz,mul_assoc]
  · rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm A]
    exact hb.trans (mul_le_mul_of_nonneg_right hM hA)

theorem price_nonneg (u : CanonPart d x.t) : 0 ≤ V₀ u := by
  have ht := (D0.tube_pos hd ε h).le
  have hr : 0 ≤ ((P7.ordered x [u.core]).map (rowDiscount x H)).prod := by
    refine List.prod_nonneg fun z hz => ?_
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hz
    exact (Real.exp_pos _).le
  exact mul_nonneg (mul_nonneg (pow_nonneg ht _) hr)
    (mul_nonneg (partBase_nonneg hd Q ε h p x w η _) (Real.exp_pos _).le)

lemma factor_list (c : List (Part d x.t)) :
    ((c.map (canonPart L₀ p)).map (factor hd ε h x H)).prod =
      τ₀ ^ degTotal (D8.uGrade c) * ((P7.ordered x c).map (rowDiscount x H)).prod := by
  rw [degTotal_uGrade_eq_sum]
  induction c with
  | nil => simp [P7.ordered]
  | cons I c ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,ih]
    simp only [factor,P7.ordered,List.map_cons,List.sum_cons,pow_add,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,List.map_append,List.prod_append,canonPart,
      stripHist]
    ring

lemma price_prod (hx : OK (L₀).K ε p x) (c : Γ₀) :
    Cluster.wt V₀ (records L₀ p c.1.1.2) =
      (τ₀ ^ degTotal (D8.uGrade c.1.1.2) *
        ((P7.ordered x c.1.1.2).map (rowDiscount x H)).prod) *
          ∏ u ∈ records L₀ p c.1.1.2, P₀ u := by
  unfold Cluster.wt price
  rw [prod_mul_distrib]
  unfold records
  rw [List.prod_toFinset _ (records_nodup hd Q ε h p x w hx c),factor_list]

lemma discount_le (hr : 1 ≤ p.R) (hH : ∀ i, 0 ≤ H i) (c : Γ₀) :
    Real.exp (-(∑ i ∈ F₀ c, K₀ i)) ≤
      ((P7.ordered x c.1.1.2).map (rowDiscount x H)).prod := by
  let E := fun j : P7.Occ x c.1.1.2 =>
    Real.exp (H (issuing x ((P7.ordered x c.1.1.2).get j)))
  have hp : 0 < ∏ j, E j := Finset.prod_pos fun _ _ => Real.exp_pos _
  have hb := IssueGeo.cut_absorb hd Q ε h p x w hr c H E hH
    (fun _ => (Real.exp_pos _).le) (by
      intro j i hidx
      simp only [E,issuing,hidx,Option.map_some,Option.getD_some,le_refl])
  have he : ∑ i ∈ F₀ c, K₀ i = ∑ i ∈ cutOptF hd Q ε h p x w c, H i := by
    rw [V2CX.sites,footprint'_eq_union,sum_union (by simp [Finset.disjoint_left]),sum_image
      (show Set.InjOn Sum.inl _ from Sum.inl_injective.injOn),sum_image
      (show Set.InjOn Sum.inr _ from Sum.inr_injective.injOn)]
    simp [cutOptF]
  rw [he]
  refine (mul_le_mul_iff_left₀ hp).mp (hb.trans_eq ?_)
  rw [← List.ofFn_getElem_eq_map,Fin.prod_ofFn]
  change 1 = (∏ j : P7.Occ x c.1.1.2,
    rowDiscount x H ((P7.ordered x c.1.1.2).get j)) * ∏ j, E j
  rw [← prod_mul_distrib]
  simp [E,rowDiscount,← Real.exp_add]

/-- A single canonical price works for every component, irrespective of
connectivity by arrows or numerical error. -/
theorem price_le (hx : OK (L₀).K ε p x) (hH : ∀ i, 0 ≤ H i) (c : Γ₀) :
    NormCX.Split.discounted F₀ R₀ δ₀ K₀ c ≤ Cluster.wt V₀ (records L₀ p c.1.1.2) := by
  let C := coeff hd Q ε h p x w η a c
  have hc : C ≤ ∏ u ∈ records L₀ p c.1.1.2, P₀ u :=
    (coeff_le_product hd Q ε h p x w η a hx c).trans
      (product_le_records hd Q ε h p x w η hx c)
  have hn : 0 ≤ C := by unfold C coeff; positivity
  have hs := discount_le hd Q ε h p x w H hx.1 hH c
  rw [price_prod hd Q ε h p x w η H hx c]
  refine le_trans ?_ (mul_le_mul
    (mul_le_mul_of_nonneg_left hs (pow_nonneg (D0.tube_pos hd ε h).le _)) hc hn
      (mul_nonneg (pow_nonneg (D0.tube_pos hd ε h).le _) ((Real.exp_pos _).le.trans hs)))
  unfold NormCX.Split.discounted atRadius V2CX.sites C coeff optW cutOptW
  exact le_of_eq (by ring)

/-- Keeping the original charge visible lets other classes use it too. -/
theorem log_price_extra (hx : OK (L₀).K ε p x) (B : Finset Γ₀)
    (hB : ∀ c ∈ B, ¬ wired c.1.1.2) (hH : ∀ i, 0 ≤ H i) (q : ℝ) (hq : 1 < q) :
    ∃ Y : Site' x → ℝ, (∀ i, 0 ≤ Y i) ∧
      (∑ i, Y i) + (∑ c ∈ B, Real.log (1 + NormCX.Split.discounted F₀ R₀ δ₀ (K₀ + Y) c)) ≤
        (1 + 2 / (q - 1)^2) * loadSq hd Q ε h p x w B V₀ q := by
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  obtain ⟨X,hX,ht⟩ := discounted hd Q ε h p x w hx hx.1 hg B hB V₀
    (price_nonneg hd Q ε h p x w η H) q hq
  let Y : Site' x → ℝ := Sum.elim X (fun _ => 0)
  have hy (i : Site' x) : 0 ≤ Y i := by cases i; exact hX _; exact le_rfl
  have hsum : ∑ i, Y i = ∑ i, X i := by
    simp only [Fintype.sum_sum_type,Y,Sum.elim_inl,Sum.elim_inr,sum_const_zero,add_zero]
  refine ⟨Y,hy,?_⟩
  rw [hsum]
  refine le_trans (add_le_add le_rfl ?_) ht
  refine sum_le_sum fun c _ => ?_
  have he : ∑ i ∈ F₀ c, Y i = ∑ i ∈ Fibre.footprint L₀ c.1.1.2, X i := by
    rw [V2CX.sites,footprint'_eq_union,sum_union (by simp [Finset.disjoint_left]),sum_image
      (show Set.InjOn Sum.inl _ from Sum.inl_injective.injOn),sum_image
      (show Set.InjOn Sum.inr _ from Sum.inr_injective.injOn)]
    simp [Y]
  refine (Real.log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg one_pos
    (NormCX.Split.discounted_nn F₀ R₀ δ₀ (atRadius_nn hd Q ε h p x w η a) (K₀+Y) c))).trans ?_
  rw [add_comm,add_sub_cancel_right]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (price_le hd Q ε h p x w η a H hx hH c) (Real.exp_pos _).le)
  unfold NormCX.Split.discounted
  simp only [Pi.add_apply,sum_add_distrib,he,neg_add,Real.exp_add]
  exact le_of_eq (by ring)

/-- The charge on issuing times plus the single-arrow-component square
controls the log price for all placements with several arrow components. -/
theorem log_price_atRadius (hx : OK (L₀).K ε p x) (B : Finset Γ₀)
    (hB : ∀ c ∈ B, ¬ wired c.1.1.2) (hH : ∀ i, 0 ≤ H i) (q : ℝ) (hq : 1 < q) :
    ∃ K : Site' x → ℝ, (∀ i, 0 ≤ K i) ∧
      (∑ i, K i) + (∑ c ∈ B, Real.log (1 + NormCX.Split.discounted F₀ R₀ δ₀ K c)) ≤
        (∑ i, H i) + (1 + 2 / (q - 1)^2) * loadSq hd Q ε h p x w B V₀ q := by
  have hk (i : Site' x) : 0 ≤ K₀ i := by cases i; exact hH _; exact le_rfl
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hb := log_price hd Q ε h p x w hx hx.1 hg B hB V₀
    (price_nonneg hd Q ε h p x w η H) q hq R₀ (atRadius_nn hd Q ε h p x w η a)
    δ₀ K₀ hk (fun c _ => price_le hd Q ε h p x w η a H hx hH c)
  simpa only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,sum_const_zero,add_zero] using hb

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
end
