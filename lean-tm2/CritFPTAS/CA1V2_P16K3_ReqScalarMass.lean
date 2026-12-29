import CritFPTAS.CA1V2_P7_alt_kimi_Fibres
import CritFPTAS.CA1V2_P7K_S2w_Rows

/-! Sum scalar destinations by declaration. A declaration is counted
once even when several constituents contain the requested tag. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqScalar
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words D4
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
variable {d : ℕ} (x : Instc d)

def accepts (r : Inc d) (D : Declaration x.V) : Prop :=
  (r.2.wd ≠ D.owner ∨ D.str = true) ∧ ∃ a ∈ D.whole, tagOf x r.1 = some a

def targets (u : List (Declaration x.V)) (r : Inc d) : List (Option ℕ) :=
  if demand r.1 then
    (u.filter (fun D => decide (accepts x r D))).map (fun D => some D.id)
  else [none]

def rate (u : List (Declaration x.V)) (r : Inc d) : ℝ := (targets x u r).length
def volume (u : List (Declaration x.V)) : ℝ := (u.map fun D => (D.whole.card : ℝ)).sum

theorem rate_nn (u : List (Declaration x.V)) (r : Inc d) : 0 ≤ rate x u r := Nat.cast_nonneg _

theorem rate_one (u : List (Declaration x.V)) {r : Inc d} (hn : demand r.1 = false) :
    rate x u r = 1 := by simp [rate,targets,hn]

theorem mem_targets (u : List (Declaration x.V)) {r : Inc d} (hd : demand r.1 = true)
    {a : Key x.V} (ht : tagOf x r.1 = some a) {D : Declaration x.V}
    (hD : D ∈ u) (hw : r.2.wd ≠ D.owner ∨ D.str = true)
    {f : Face x.V} (hf : f ∈ D.faces) (ha : a ∈ f.tags) : some D.id ∈ targets x u r := by
  have hk : a ∈ D.whole := mem_biUnion.mpr
    ⟨f.tags,List.mem_toFinset.mpr (List.mem_map.mpr ⟨f,hf,rfl⟩),ha⟩
  have h : accepts x r D := ⟨hw,a,hk,ht⟩
  rw [targets, if_pos hd]
  exact List.mem_map.mpr ⟨D, List.mem_filter.mpr ⟨hD,decide_eq_true h⟩, rfl⟩

theorem rate_cons (D : Declaration x.V) (u : List (Declaration x.V))
    (r : Inc d) (hd : demand r.1 = true) :
    rate x (D :: u) r = (if accepts x r D then 1 else 0) + rate x u r := by
  by_cases h : accepts x r D <;> simp [rate,targets,hd,h,add_comm]

theorem card_price {Ω : Type} (s : Finset Ω) (key : Ω → List (Option ℕ))
    (hi : Set.InjOn key (s : Set Ω)) (u : List (Declaration x.V)) (rs : List (Inc d))
    (hm : ∀ γ ∈ s, key γ ∈ D4.product (rs.map (targets x u))) :
    (s.card : ℝ) ≤ (rs.map (rate x u)).prod := by
  have hs : s.image key ⊆ (D4.product (rs.map (targets x u))).toFinset := by
    intro y hy
    obtain ⟨γ,hγ,rfl⟩ := mem_image.mp hy
    exact List.mem_toFinset.mpr (hm γ hγ)
  have hc := (card_le_card hs).trans (List.toFinset_card_le _)
  rw [card_image_of_injOn hi, P7.altKimi.product_length] at hc
  refine (Nat.cast_le.mpr hc).trans_eq ?_
  clear hc hs hm
  induction rs with
  | nil => simp
  | cons r rs ih =>
    rw [List.map_cons,List.map_cons,List.prod_cons,Nat.cast_mul,ih]
    rfl

variable {ι : Type} (I : Finset ι) (r : ι → Inc d) (f : ι → ℝ)

def incoming (a : Key x.V) : ℝ :=
  ∑ i ∈ I, if tagOf x (r i).1 = some a then f i else 0

private theorem one_set (hf : ∀ i ∈ I, 0 ≤ f i) {K : ℝ}
    (hk : ∀ a, incoming x I r f a ≤ K) (D : Declaration x.V) :
    (∑ i ∈ I, f i * (if accepts x (r i) D then 1 else 0)) ≤ K * D.whole.card := by
  have hn (i : ι) (hi : i ∈ I) (a : Key x.V) :
      0 ≤ if tagOf x (r i).1 = some a then f i else 0 := ite_nonneg (hf i hi) le_rfl
  calc
    _ ≤ ∑ i ∈ I, ∑ a ∈ D.whole,
        if tagOf x (r i).1 = some a then f i else 0 := by
      refine sum_le_sum fun i hi => ?_
      split
      next h =>
        obtain ⟨a,ha,he⟩ := h.2
        rw [mul_one]
        refine le_trans (le_of_eq ?_) (single_le_sum (fun a _ => hn i hi a) ha)
        exact (if_pos he).symm
      next =>
        rw [mul_zero]
        exact sum_nonneg fun a _ => hn i hi a
    _ = ∑ a ∈ D.whole, incoming x I r f a := sum_comm
    _ ≤ ∑ _a ∈ D.whole, K := sum_le_sum fun a _ => hk a
    _ = _ := by rw [sum_const,nsmul_eq_mul,mul_comm]

theorem rate_sum (hf : ∀ i ∈ I, 0 ≤ f i) (hd : ∀ i ∈ I, demand (r i).1 = true)
    {K : ℝ} (hk : ∀ a, incoming x I r f a ≤ K) (u : List (Declaration x.V)) :
    (∑ i ∈ I, f i * rate x u (r i)) ≤ K * volume x u := by
  induction u with
  | nil =>
    rw [show volume x [] = 0 from rfl,mul_zero]
    exact le_of_eq (sum_eq_zero fun i hi => by simp [rate,targets,hd i hi])
  | cons D u ih =>
    have he (i : ι) (hi : i ∈ I) : f i * rate x (D :: u) (r i) =
        f i * (if accepts x (r i) D then 1 else 0) + f i * rate x u (r i) := by
      rw [rate_cons x D u (r i) (hd i hi),mul_add]
    rw [sum_congr rfl he,sum_add_distrib,
      show volume x (D :: u) = D.whole.card + volume x u from rfl,mul_add]
    exact add_le_add (one_set x I r f hf hk D) ih

/-- A fixed charge B for each selected row leaves a cost of K/B per
tag of the receiving declarations. -/
theorem selected_bound (hf : ∀ i ∈ I, 0 ≤ f i)
    (hd : ∀ i ∈ I, demand (r i).1 = true)
    {K B : ℝ} (hk : ∀ a, incoming x I r f a ≤ K) (hB : 0 < B)
    (u : List (Declaration x.V)) :
    (∏ i ∈ I, f i * rate x u (r i)) ≤ B ^ I.card * Real.exp (K / B * volume x u) := by
  have hs := rate_sum x I r f hf hd hk u
  have hb (y : ℝ) : y ≤ B * Real.exp (y / B) := by
    rw [mul_comm B,← div_le_iff₀ hB]
    exact (le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)
  refine (prod_le_prod₀ (s := I) (f := fun i => f i * rate x u (r i))
    (fun i hi => mul_nonneg (hf i hi) (rate_nn ..)) (fun i _ => hb _)).trans ?_
  rw [prod_mul_distrib,prod_const,← Real.exp_sum,← sum_div,div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right hs hB.le)) (pow_nonneg hB.le _)

/-- Sum optional leaf menus with all receiving declarations held fixed.
Different rows can hit the same declaration or the same tag. -/
theorem leaves {α : Type} (M : ι → Finset α) (q : ι → α → Inc d) (v : ι → α → ℝ)
    (hv : ∀ i ∈ I, ∀ a ∈ M i, 0 ≤ v i a)
    (hd : ∀ i ∈ I, ∀ a ∈ M i, demand (q i a).1 = true)
    {K : ℝ} (hk : ∀ z : Key x.V,
      (∑ i ∈ I, ∑ a ∈ M i, if tagOf x (q i a).1 = some z then v i a else 0) ≤ K)
    (u : List (Declaration x.V)) :
    (∏ i ∈ I, (1 + ∑ a ∈ M i, v i a * rate x u (q i a))) ≤
      Real.exp (K * volume x u) := by
  let M' : (i : ι) → Finset ((fun _ : ι => α) i) := M
  have hs : (∑ i ∈ I, ∑ a ∈ M i, v i a * rate x u (q i a)) ≤ K * volume x u := by
    have he := rate_sum x (I.sigma M') (fun z => q z.1 z.2) (fun z => v z.1 z.2)
      (fun z hz => hv z.1 (mem_sigma.mp hz).1 z.2 (mem_sigma.mp hz).2)
      (fun z hz => hd z.1 (mem_sigma.mp hz).1 z.2 (mem_sigma.mp hz).2)
      (K := K) (fun a => by rw [incoming,sum_sigma]; exact hk a) u
    rw [sum_sigma] at he
    exact he
  refine le_trans ?_ (Real.exp_le_exp.mpr hs)
  rw [Real.exp_sum]
  refine prod_le_prod₀ (fun i hi => add_nonneg zero_le_one
    (sum_nonneg fun a ha => mul_nonneg (hv i hi a ha) (rate_nn ..))) ?_
  intro i _
  rw [add_comm]
  exact Real.add_one_le_exp _

end CritFPTAS.CA1V2J.P16.P16K3.ReqScalar
end
