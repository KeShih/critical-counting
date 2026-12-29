import CritFPTAS.CA1V2_P16K3_ArrowPrice

/-!
# A common square estimate for arrow components

Normalize U2, U4 and N16 corrections by the positive marker at their issuing
time. The same absolute weights cover clean and discounted components.
Loads include time sites and output darts. Only the time footprint pays
for attachments.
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
  (M H : Fin (x.t + 1) → ℝ)

local notation "L₀" => (plan hd Q ε h)
local notation "Γ₀" => (CutOptComp hd Q ε h p x w)
local notation "δ₀" => (δK hd ε h)
local notation "τ₀" => (D0.tube hd ε h)
local notation "R₀" => (atRadius hd Q ε h p x w η a)
local notation "F₀" => (V2CX.sites hd Q ε h p x w)
local notation "K₀" => (Sum.elim H (fun _ : D8.Dart x => (0 : ℝ)))
local notation "P₀" => (partPrice hd Q ε h p x w η)

local notation "V₀" => (price hd Q ε h p x w η H)
local notation "N₀" => (V2CX.numerical hd Q ε h p x w)

def marked (e : P7.Entry d) : Prop :=
  (∃ j, e.2.1.term = .n16E j) ∨ (∃ g j, e.2.1.term = .u4E g j) ∨
    (D4.short e.2.1 = true ∧ (e.2.1.term = .u2lo ∨ ∃ j, e.2.1.term = .u2hi j))

def hasMark (c : List (Part d x.t)) : Prop := ∃ e ∈ P7.ordered x c, marked e

theorem hasMark_iff (c : Γ₀) : hasMark x c.1.1.2 ↔
    N₀ c ∨ ∃ I ∈ c.1.1.2, ∃ q ∈ D4.rows I.recd, ∃ j, q.1.term = .n16E j := by
  constructor
  · rintro ⟨e,he,hm⟩
    obtain ⟨I,hI,q,hq,rfl⟩ := P7K.S4c.mem_ordered x he
    rcases hm with hm|hm
    · exact Or.inr ⟨I,hI,q,hq,hm⟩
    · exact Or.inl ⟨I,hI,q,hq,hm⟩
  · rintro (⟨I,hI,q,hq,hm⟩|⟨I,hI,q,hq,hm⟩)
    · exact ⟨(I.recd,q),List.mem_flatMap.mpr ⟨I,hI,List.mem_map_of_mem hq⟩,Or.inr hm⟩
    · exact ⟨(I.recd,q),List.mem_flatMap.mpr ⟨I,hI,List.mem_map_of_mem hq⟩,Or.inl hm⟩

def rebate (e : P7.Entry d) : ℝ := if marked e then (M (issuing x e))⁻¹ else 1

def rowMajor (e : P7.Entry d) : ℝ :=
  ‖unitFixedRow L₀ p x w hd η e‖ * rebate x M e

def major (u : CanonPart d x.t) : ℝ :=
  (τ₀ ^ degTotal u.core.intrinsic * ((P7.ordered x [u.core]).map (rebate x M)).prod) * P₀ u

local notation "U₀" => (major hd Q ε h p x w η M)

theorem major_eq (u : CanonPart d x.t) :
    U₀ u =
      τ₀ ^ degTotal u.core.intrinsic * Real.exp (L₀).K.ν ^ u.core.cost *
        oneOuter hd Q ε h p x w (localPart x u) *
        ((P7.ordered x [u.core]).map (rowMajor hd Q ε h p x w η M)).prod *
        Real.exp (δ₀ * ((sites' L₀ x u.core).card : ℝ)) := by
  have ho : P7.ordered x [localPart x u] = P7.ordered x [u.core] := rfl
  have hs : sites' L₀ x (localPart x u) = sites' L₀ x u.core := rfl
  have hc : (localPart x u).cost = u.core.cost := rfl
  have hr : rowMajor hd Q ε h p x w η M =
      fun e => ‖unitFixedRow L₀ p x w hd η e‖ * rebate x M e := rfl
  simp only [major,partPrice,partBase,D8.zGrade,outerBound,List.map_singleton,
    List.prod_singleton,List.sum_singleton,rowCost_list,hr,List.prod_map_mul,ho,hs,hc]
  ring

lemma rebate_nonneg (hm : ∀ i, 0 < M i) (e : P7.Entry d) : 0 ≤ rebate x M e := by
  unfold rebate
  split
  · exact (inv_pos.mpr (hm _)).le
  · exact zero_le_one

theorem major_nonneg (hm : ∀ i, 0 < M i) (u : CanonPart d x.t) : 0 ≤ U₀ u := by
  have hr : 0 ≤ ((P7.ordered x [u.core]).map (rebate x M)).prod := by
    refine List.prod_nonneg fun z hz => ?_
    obtain ⟨e,_,rfl⟩ := List.mem_map.mp hz
    exact rebate_nonneg x M hm _
  exact mul_nonneg (mul_nonneg (pow_nonneg (D0.tube_pos hd ε h).le _) hr)
    (mul_nonneg (partBase_nonneg hd Q ε h p x w η _) (Real.exp_pos _).le)

theorem rowMajor_sum {ι : Type*} (T : Finset ι) (e : ι → P7.Entry d) (v : ι → ℝ)
    (j : Fin (x.t+1)) (hj : ∀ z ∈ T, issuing x (e z) = j)
    (hm : 0 < M j) (hb : ∀ z ∈ T, marked (e z)) (A : ℝ)
    (hp : ∑ z ∈ T, v z * ‖unitFixedRow L₀ p x w hd η (e z)‖ ≤ M j * A) :
    ∑ z ∈ T, v z * rowMajor hd Q ε h p x w η M (e z) ≤ A := by
  refine le_trans (b := (∑ z ∈ T, v z * ‖unitFixedRow L₀ p x w hd η (e z)‖) *
    (M j)⁻¹) (le_of_eq ?_) ?_
  · rw [sum_mul]
    exact sum_congr rfl fun z hz => by rw [rowMajor,rebate,if_pos (hb z hz),hj z hz,mul_assoc]
  · rw [← div_eq_mul_inv,div_le_iff₀ hm,mul_comm A]
    exact hp

lemma rowDiscount_le (hm : ∀ i, 0 < M i) (hh : ∀ i, 0 ≤ H i)
    (hM : ∀ i, M i ≤ Real.exp (H i)) (e : P7.Entry d) :
    rowDiscount x H e ≤ rebate x M e := by
  unfold rebate rowDiscount
  split
  · rw [Real.exp_neg]
    simpa only [one_div] using one_div_le_one_div_of_le (hm (issuing x e)) (hM _)
  · exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hh _))

lemma product_le {α : Type*} (f g : α → ℝ) (hf : ∀ e, 0 ≤ f e) (h : ∀ e, f e ≤ g e)
    (c : List α) : (c.map f).prod ≤ (c.map g).prod := by
  induction c with
  | nil => exact le_rfl
  | cons e c ih =>
    simp only [List.map_cons,List.prod_cons]
    refine mul_le_mul (h e) ih (List.prod_nonneg ?_) ((hf e).trans (h e))
    intro z hz
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
    exact hf a

lemma product_one {α : Type*} (f g : α → ℝ) (hf : ∀ e, 0 ≤ f e) (h : ∀ e, f e ≤ g e)
    (c : List α) (a : α) (ha : a ∈ c) (b : ℝ) (hb : f a ≤ b * g a) :
    (c.map f).prod ≤ b * (c.map g).prod := by
  induction c with
  | nil => cases ha
  | cons e c ih =>
    simp only [List.map_cons,List.prod_cons]
    have hn : 0 ≤ (c.map f).prod := by
      refine List.prod_nonneg fun z hz => ?_
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hz
      exact hf a
    rcases List.mem_cons.mp ha with he | ha
    · subst e
      rw [← mul_assoc]
      exact mul_le_mul hb (product_le f g hf h c) hn ((hf a).trans hb)
    · rw [mul_left_comm b]
      exact mul_le_mul (h e) (ih ha) hn ((hf e).trans (h e))

theorem price_le_major (hm : ∀ i, 0 < M i) (hh : ∀ i, 0 ≤ H i)
    (hM : ∀ i, M i ≤ Real.exp (H i)) (u : CanonPart d x.t) : V₀ u ≤ U₀ u := by
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (product_le (rowDiscount x H) (rebate x M) (fun _ => (Real.exp_pos _).le)
      (rowDiscount_le x M H hm hh hM) _) (pow_nonneg (D0.tube_pos hd ε h).le _))
    (mul_nonneg (partBase_nonneg hd Q ε h p x w η _) (Real.exp_pos _).le)

def radialBase (c : List (Part d x.t)) :=
  τ₀ ^ degTotal (D8.uGrade c) * ∏ u ∈ records L₀ p c, P₀ u

local notation "B₀" => (radialBase hd Q ε h p x w η)

lemma radialBase_nonneg (c : List (Part d x.t)) : 0 ≤ B₀ c :=
  mul_nonneg (pow_nonneg (D0.tube_pos hd ε h).le _) (prod_nonneg fun _ _ =>
    mul_nonneg (partBase_nonneg hd Q ε h p x w η _) (Real.exp_pos _).le)

theorem major_prod (c : List (Part d x.t)) (hn : (c.map (canonPart L₀ p)).Nodup) :
    Cluster.wt U₀ (records L₀ p c) =
      ((P7.ordered x c).map (rebate x M)).prod * B₀ c := by
  let f := fun u : CanonPart d x.t =>
    τ₀ ^ degTotal u.core.intrinsic * ((P7.ordered x [u.core]).map (rebate x M)).prod
  have he (l : List (Part d x.t)) :
      ((l.map (canonPart L₀ p)).map f).prod =
        τ₀ ^ degTotal (D8.uGrade l) * ((P7.ordered x l).map (rebate x M)).prod := by
    rw [degTotal_uGrade_eq_sum]
    induction l with
    | nil => simp [P7.ordered]
    | cons I l ih =>
      rw [List.map_cons,List.map_cons,List.prod_cons,ih]
      simp only [f,P7.ordered,List.map_cons,List.sum_cons,pow_add,List.flatMap_cons,
        List.flatMap_nil,List.append_nil,List.map_append,List.prod_append,canonPart,stripHist]
      ring
  unfold Cluster.wt major radialBase
  rw [prod_mul_distrib]
  unfold records
  rw [List.prod_toFinset _ hn]
  change ((c.map (canonPart L₀ p)).map f).prod * _ = _
  rw [he]
  ring

theorem major_clean (c : List (Part d x.t)) (hn : (c.map (canonPart L₀ p)).Nodup)
    (hc : ¬ hasMark x c) : Cluster.wt U₀ (records L₀ p c) = B₀ c := by
  rw [major_prod hd Q ε h p x w η M c hn]
  suffices ((P7.ordered x c).map (rebate x M)).prod = 1 by rw [this,one_mul]
  refine List.prod_eq_one fun z hz => ?_
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hz
  exact if_neg (fun hm => hc ⟨e,he,hm⟩)

theorem clean_le (hx : OK (L₀).K ε p x) (c : Γ₀) (hc : ¬ hasMark x c.1.1.2) :
    Real.exp (δ₀ * (F₀ c).card) * R₀ c ≤ Cluster.wt U₀ (records L₀ p c.1.1.2) := by
  have hr := price_le hd Q ε h p x w η a 0 hx (fun _ => le_rfl) c
  rw [price_prod hd Q ε h p x w η 0 hx c] at hr
  rw [major_clean hd Q ε h p x w η M _ (records_nodup hd Q ε h p x w hx c) hc]
  have ho : rowDiscount x 0 = fun _ => 1 := by ext; simp [rowDiscount]
  have hs : (Sum.elim (0 : Fin (x.t+1) → ℝ) (fun _ : D8.Dart x => (0 : ℝ))) =
      fun _ => 0 := by ext i; cases i <;> rfl
  simpa [NormCX.Split.discounted,hs,ho,radialBase] using hr

def residual (i : Fin (x.t+1)) := M i * Real.exp (-H i)

theorem marked_le (hx : OK (L₀).K ε p x) (hm : ∀ i, 0 < M i) (hh : ∀ i, 0 ≤ H i)
    (hM : ∀ i, M i ≤ Real.exp (H i)) (c : Γ₀) (hc : hasMark x c.1.1.2) :
    ∃ i ∈ cutOptF hd Q ε h p x w c, NormCX.Split.discounted F₀ R₀ δ₀ K₀ c ≤
      residual x M H i * Cluster.wt U₀ (records L₀ p c.1.1.2) := by
  obtain ⟨e,he,hb⟩ := hc
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hi : issuing x e ∈ cutOptF hd Q ε h p x w c := by
    obtain ⟨f,hf⟩ := IssueGeo.index_geometry hx.1 hg c.1.2 c.2.1
    obtain ⟨j,rfl⟩ := List.mem_iff_get.mp he
    obtain ⟨s,hs⟩ := (hf j).2.2
    simp only [issuing,hs,Option.map_some,Option.getD_some,IssueGeo.issue]
    exact (hf j).1
  have hrow : rowDiscount x H e ≤ residual x M H (issuing x e) * rebate x M e := by
    rw [rebate,if_pos hb,residual,mul_right_comm,mul_inv_cancel₀ (hm _).ne',one_mul]
    exact le_rfl
  refine ⟨_,hi,(price_le hd Q ε h p x w η a H hx hh c).trans ?_⟩
  rw [major_prod hd Q ε h p x w η M _ (records_nodup hd Q ε h p x w hx c),
    price_prod hd Q ε h p x w η H hx c]
  have hprod := mul_le_mul_of_nonneg_right (product_one (rowDiscount x H) (rebate x M)
    (fun _ => (Real.exp_pos _).le) (rowDiscount_le x M H hm hh hM)
    _ e he _ hrow) (radialBase_nonneg hd Q ε h p x w η c.1.1.2)
  rw [← mul_assoc (residual x M H _)]
  refine le_trans (le_of_eq ?_) hprod
  unfold radialBase
  ring

section Loads

variable (G : Finset (Finset (CanonPart d x.t))) (v : CanonPart d x.t → ℝ) (q : ℝ)

def extended (L : Plan d) (x : Instc d) (u : CanonPart d x.t) := sites' L x u.core

def psiLoad (i : Site' x) :=
  ∑ S ∈ G.filter (fun S => i ∈ S.biUnion (extended L₀ x)), Cluster.raised v (sites L₀) q S

def psi := ∑ i, psiLoad hd Q ε h x G v q i ^ 2

local notation "Z₀" => (psiLoad hd Q ε h x G v q)
local notation "Ψ₀" => (psi hd Q ε h x G v q)

lemma time_le_psi : (∑ i, Z₀ (Sum.inl i) ^ 2) ≤ Ψ₀ := by
  rw [psi,Fintype.sum_sum_type]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)

lemma extended_union (L : Plan d) (p : Par) (x : Instc d) (c : List (Part d x.t)) :
    (records L p c).biUnion (extended L x) = footprint' L x c := by
  induction c with
  | nil => simp [records,footprint']
  | cons I c ih =>
    rw [show records L p (I::c) = insert (canonPart L p I) (records L p c) by
      simp [records],biUnion_insert,ih,footprint'_cons]
    rfl

lemma footprint_inl (L : Plan d) (x : Instc d) (c : List (Part d x.t))
    (i : Fin (x.t+1)) (hi : i ∈ Fibre.footprint L c) :
    Sum.inl i ∈ footprint' L x c := by
  rw [footprint'_eq_union]
  exact mem_union_left _ (mem_image_of_mem _ hi)

lemma psiLoad_nonneg (hv : ∀ u, 0 ≤ v u) (hq : 1 ≤ q) (i : Site' x) : 0 ≤ Z₀ i :=
  sum_nonneg fun S _ => mul_nonneg (Cluster.wt_nonneg v hv S)
    (pow_nonneg (zero_le_one.trans hq) _)

/-- Each member of a finite index family supplies a distinct arrow block at this site. -/
theorem charge_at {α : Type*} (B : Finset α) (X : α → ℝ) (decode : α → (Finset (CanonPart d x.t)))
    (hv : ∀ u, 0 ≤ v u) (hq : 1 ≤ q) (hi : Set.InjOn decode (B : Set α))
    (i : Site' x) (hG : ∀ c ∈ B, decode c ∈ G)
    (hs : ∀ c ∈ B, i ∈ (decode c).biUnion (extended L₀ x))
    (hc : ∀ c ∈ B, X c ≤ Cluster.wt v (decode c)) :
    ∑ c ∈ B, X c ≤ Z₀ i := by
  have hsub : B.image decode ⊆ G.filter (fun S => i ∈ S.biUnion (extended L₀ x)) := by
    intro S hS
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hS
    exact mem_filter.mpr ⟨hG c hc,hs c hc⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := Cluster.raised v (sites L₀) q)
    hsub (fun S _ _ => mul_nonneg (Cluster.wt_nonneg v hv S)
      (pow_nonneg (zero_le_one.trans hq) _)))
  rw [sum_image hi]
  exact sum_le_sum fun c h => (hc c h).trans
    (le_mul_of_one_le_right (Cluster.wt_nonneg v hv _) (one_le_pow₀ hq))

theorem loadSq_le (hv : ∀ u, 0 ≤ v u) (hq : 1 ≤ q) (B : Finset Γ₀)
    (hG : Cluster.blocks adj (families hd Q ε h p x w B) ⊆ G)
    (u : CanonPart d x.t → ℝ) (hu : ∀ z, 0 ≤ u z) (hle : ∀ z, u z ≤ v z) :
    loadSq hd Q ε h p x w B u q ≤ Ψ₀ := by
  refine le_trans ?_ (time_le_psi hd Q ε h x G v q)
  refine sum_le_sum fun i _ => pow_le_pow_left₀
    (Cluster.load_nonneg _ _ _ _ _ hu (zero_le_one.trans hq) i) ?_ 2
  have hsub : (Cluster.blocks adj (families hd Q ε h p x w B)).filter
      (fun S => i ∈ S.biUnion (sites L₀)) ⊆
      G.filter (fun S => Sum.inl i ∈ S.biUnion (extended L₀ x)) := by
    intro S hS
    obtain ⟨hS,hi⟩ := mem_filter.mp hS
    obtain ⟨r,hr,hir⟩ := mem_biUnion.mp hi
    exact mem_filter.mpr ⟨hG hS,mem_biUnion.mpr
      ⟨r,hr,mem_union_left _ (mem_image_of_mem Sum.inl hir)⟩⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f := Cluster.raised v (sites L₀) q)
    hsub (fun S _ _ => mul_nonneg (Cluster.wt_nonneg v hv S)
      (pow_nonneg (zero_le_one.trans hq) _)))
  exact sum_le_sum fun S _ => mul_le_mul_of_nonneg_right
    (prod_le_prod₀ (fun z _ => hu z) (fun z _ => hle z))
    (pow_nonneg (zero_le_one.trans hq) _)

/-- Pay the time tilt record by record before summing over directed forests. -/
theorem psiLoad_le (hv : ∀ u, 0 ≤ v u) (hq : 1 ≤ q) (i : Site' x) :
    Z₀ i ≤ ∑ S ∈ G.filter (fun S => ∃ u ∈ S, i ∈ extended L₀ x u),
      ∏ u ∈ S, v u * q ^ (sites L₀ u).card := by
  have he : G.filter (fun S => i ∈ S.biUnion (extended L₀ x)) =
      G.filter (fun S => ∃ u ∈ S, i ∈ extended L₀ x u) := by
    ext S
    simp only [mem_filter,mem_biUnion]
  rw [psiLoad,he]
  refine sum_le_sum fun S _ => ?_
  rw [prod_mul_distrib,prod_pow_eq_pow_sum]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_right₀ hq (card_biUnion_le ..)) (Cluster.wt_nonneg v hv S)

end Loads

variable (G : Finset (Finset (CanonPart d x.t))) (q : ℝ) (B : Finset (CutOptComp hd Q ε h p x w))
local notation "Z₁" => (psiLoad hd Q ε h x G U₀ q)
local notation "Ψ₁" => (psi hd Q ε h x G U₀ q)
local notation "A₁" => (Cluster.blocks adj (families hd Q ε h p x w B))
local notation "S₁" => (V2CX.Markers.sys F₀ (V2CX.occupied hd Q ε h p x w))

theorem in_blocks {c : Γ₀} (hc : c ∈ B) (hw : wired c.1.1.2) :
    records L₀ p c.1.1.2 ∈ A₁ := by
  refine mem_biUnion.mpr ⟨records L₀ p c.1.1.2,?_,mem_filter.mpr
    ⟨mem_powerset.mpr Subset.rfl, Cluster.Closed.refl _, ?_⟩⟩
  · exact mem_image_of_mem _ hc
  · exact linked_of_wired L₀ p _ (records_node_inj c.1.2 c.2.2.1) hw

theorem clean_sq (hx : OK (L₀).K ε p x) (hm : ∀ i, 0 < M i)
    (hq : 1 ≤ q) (hG : A₁ ⊆ G)
    (hB : ∀ c ∈ B, wired c.1.1.2 ∧ ¬ hasMark x c.1.1.2) :
    (S₁).Qsum δ₀ R₀ B ≤ Ψ₁ := by
  let f := fun c : Γ₀ => records L₀ p c.1.1.2
  have hi : Function.Injective f := by
    intro c c' he
    exact Subtype.ext (placed_canon_toFinset_injective hd Q ε h p x w hx he)
  refine sum_le_sum fun i _ => pow_le_pow_left₀ ?_ ?_ 2
  · exact sum_nonneg fun c _ => mul_nonneg (Real.exp_pos _).le
      (atRadius_nn hd Q ε h p x w η a c)
  · refine charge_at hd Q ε h x G U₀ q (B.filter (fun c => i ∈ F₀ c))
      (fun c => Real.exp (δ₀ * (F₀ c).card) * R₀ c) f
      (major_nonneg hd Q ε h p x w η M hm) hq hi.injOn i ?_ ?_ ?_
    · intro c hc
      have hb := (mem_filter.mp hc).1
      exact hG (in_blocks hd Q ε h p x w B hb (hB c hb).1)
    · intro c hc
      rw [show f c = records L₀ p c.1.1.2 from rfl,extended_union]
      exact (mem_filter.mp hc).2
    · exact fun c hc => clean_le hd Q ε h p x w η a M hx c (hB c (mem_filter.mp hc).1).2

theorem unwired_log (hx : OK (L₀).K ε p x) (hm : ∀ i, 0 < M i) (hh : ∀ i, 0 ≤ H i)
    (hM : ∀ i, M i ≤ Real.exp (H i)) (hq : 1 < q) (hG : A₁ ⊆ G)
    (hB : ∀ c ∈ B, ¬ wired c.1.1.2) :
    ∃ Y : Site' x → ℝ, (∀ i, 0 ≤ Y i) ∧
      (∑ i, Y i) + (∑ c ∈ B, Real.log (1 + NormCX.Split.discounted F₀ R₀ δ₀ (K₀ + Y) c)) ≤
        (1 + 2 / (q - 1)^2) * Ψ₁ := by
  obtain ⟨Y,hy,hb⟩ := log_price_extra hd Q ε h p x w η a H hx B hB hh q hq
  exact ⟨Y,hy,hb.trans (mul_le_mul_of_nonneg_left
    (loadSq_le hd Q ε h p x w G U₀ q (major_nonneg hd Q ε h p x w η M hm) hq.le B hG V₀
      (price_nonneg hd Q ε h p x w η H) (price_le_major hd Q ε h p x w η M H hm hh hM))
    (by positivity))⟩

theorem marked_log (hx : OK (L₀).K ε p x) (hm : ∀ i, 0 < M i) (hh : ∀ i, 0 ≤ H i)
    (hM : ∀ i, M i ≤ Real.exp (H i)) (hq : 1 ≤ q) (hG : A₁ ⊆ G)
    (hB : ∀ c ∈ B, wired c.1.1.2 ∧ hasMark x c.1.1.2) :
    (∑ c ∈ B, Real.log (1 + NormCX.Split.discounted F₀ R₀ δ₀ K₀ c)) ≤
      ((∑ i, residual x M H i ^ 2) + Ψ₁) / 2 := by
  let f := fun c : Γ₀ => records L₀ p c.1.1.2
  have hi : Function.Injective f := by
    intro c c' he
    exact Subtype.ext (placed_canon_toFinset_injective hd Q ε h p x w hx he)
  let t := residual x M H
  have ht (i) : 0 ≤ t i := mul_nonneg (hm i).le (Real.exp_pos _).le
  have hv := major_nonneg hd Q ε h p x w η M hm
  have hb : ∀ c ∈ B, Real.log (1 + NormCX.Split.discounted F₀ R₀ δ₀ K₀ c) ≤
      ∑ i : Fin (x.t+1), if Sum.inl i ∈ F₀ c then t i * Cluster.wt U₀ (f c) else 0 := by
    intro c hc
    obtain ⟨i,hi,he⟩ := marked_le hd Q ε h p x w η a M H hx hm hh hM c (hB c hc).2
    have hlog := Real.log_le_sub_one_of_pos (add_pos_of_pos_of_nonneg one_pos
      (NormCX.Split.discounted_nn F₀ R₀ δ₀ (atRadius_nn hd Q ε h p x w η a) K₀ c))
    rw [add_sub_cancel_left] at hlog
    refine hlog.trans (he.trans ?_)
    rw [← sum_filter]
    exact single_le_sum (fun j _ => mul_nonneg (ht j) (Cluster.wt_nonneg _ hv _))
      (mem_filter.mpr ⟨mem_univ i,footprint_inl L₀ x _ i hi⟩)
  refine (sum_le_sum hb).trans ?_
  rw [sum_comm]
  refine le_trans (b := ∑ i, (t i ^ 2 + Z₁ (Sum.inl i) ^ 2) / 2) ?_ ?_
  · refine sum_le_sum fun i _ => ?_
    rw [← sum_filter,← mul_sum]
    have hu : (∑ c ∈ B.filter (fun c => Sum.inl i ∈ F₀ c), Cluster.wt U₀ (f c)) ≤
        Z₁ (Sum.inl i) := by
      refine charge_at hd Q ε h x G U₀ q _ _ f hv hq hi.injOn _ ?_ ?_ (fun _ _ => le_rfl)
      · intro c hc
        have hbc := (mem_filter.mp hc).1
        exact hG (in_blocks hd Q ε h p x w B hbc (hB c hbc).1)
      · intro c hc
        rw [show f c = records L₀ p c.1.1.2 from rfl,extended_union]
        exact (mem_filter.mp hc).2
    refine (mul_le_mul_of_nonneg_left hu (ht i)).trans ?_
    nlinarith only [sq_nonneg (t i - Z₁ (Sum.inl i))]
  · rw [← sum_div,sum_add_distrib]
    exact div_le_div_of_nonneg_right
      (add_le_add le_rfl (time_le_psi hd Q ε h x G U₀ q)) (by norm_num)

local notation "W₀" => (rawExact hd Q ε h p x w η a 1 1 0 (firstOrder Q x.t))
local notation "D₀" => (partBase hd Q ε h p x w η)

/-- The radial estimate also applies to components replayed without
permanent obstacles. It uses only their terminal kind. -/
theorem raw_le_radial (c : List (Part d x.t))
    (hn : (c.map (canonPart L₀ p)).Nodup)
    (ht : ∀ I ∈ c, ∃ u, D4.terminal I.hist = .wd u)
    (hc : ‖W₀ c‖ ≤ outerBound hd Q ε h p x w c * rowCost hd Q ε h p x w η c) :
    τ₀ ^ degTotal (D8.uGrade c) * Real.exp (L₀).K.ν ^ D8.zGrade c * ‖W₀ c‖ ≤ B₀ c := by
  have hp (I : Part d x.t) (hI : I ∈ c) :
      D₀ [I] ≤ P₀ (canonPart L₀ p I) := by
    have he : tags L₀ x w (localPart x (canonPart L₀ p I)) = tags L₀ x w I := by
      obtain ⟨u,hu⟩ := ht I hI
      have he : D4.terminal (localPart x (canonPart L₀ p I)).hist = .wd u := hu
      unfold tags D4.tagSets D4.declarations
      rw [he,hu]
      rfl
    have hb : P₀ (canonPart L₀ p I) =
        D₀ [I] * Real.exp (δ₀ * ((sites' L₀ x I).card : ℝ)) := by
      simp only [partPrice,partBase,outerBound,List.map_singleton,oneOuter,Outer.demands,Outer.volume,he]
      rfl
    rw [hb]
    exact le_mul_of_one_le_right (partBase_nonneg hd Q ε h p x w η _)
      (Real.one_le_exp (mul_nonneg (δK_pos hd ε h).le (Nat.cast_nonneg _)))
  have hprod (l : List (Part d x.t)) (hl : ∀ I ∈ l, I ∈ c) :
      D₀ l ≤ ((l.map (canonPart L₀ p)).map P₀).prod := by
    induction l with
    | nil => simp [partBase,outerBound,D8.zGrade,rowCost_list,P7.ordered]
    | cons I l ih =>
      rw [partBase_cons,List.map_cons,List.map_cons,List.prod_cons]
      have hI := hp I (hl I List.mem_cons_self)
      exact mul_le_mul hI (ih fun J hj => hl J (List.mem_cons_of_mem _ hj))
        (partBase_nonneg hd Q ε h p x w η _) ((partBase_nonneg hd Q ε h p x w η _).trans hI)
  rw [radialBase,records,List.prod_toFinset _ hn,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left hc
    (pow_nonneg (Real.exp_pos _).le _)).trans (hprod c fun _ h => h))
    (pow_nonneg (D0.tube_pos hd ε h).le _)

/-- Additional time-site bound, applicable to the clean archive at
empty permanent obstacles. -/
theorem archive_sq {α : Type*} (S : Finset α) (c : α → List (Part d x.t))
    (hm : ∀ i, 0 < M i) (hq : 1 ≤ q)
    (hG : ∀ z ∈ S, wired (c z) → records L₀ p (c z) ∈ G)
    (hinj : Set.InjOn (fun z => records L₀ p (c z)) (S : Set α))
    (hn : ∀ z ∈ S, ((c z).map (canonPart L₀ p)).Nodup)
    (ht : ∀ z ∈ S, ∀ I ∈ c z, ∃ u, D4.terminal I.hist = .wd u)
    (hc : ∀ z ∈ S, ¬ hasMark x (c z))
    (hp : ∀ z ∈ S, ‖W₀ (c z)‖ ≤
      outerBound hd Q ε h p x w (c z) * rowCost hd Q ε h p x w η (c z)) :
    (∑ i : Fin (x.t+1), (∑ z ∈ S.filter (fun z =>
      wired (c z) ∧ i ∈ Fibre.footprint L₀ (c z)),
        τ₀ ^ degTotal (D8.uGrade (c z)) * Real.exp (L₀).K.ν ^ D8.zGrade (c z) *
          ‖W₀ (c z)‖)^2) ≤ Ψ₁ := by
  refine le_trans ?_ (time_le_psi hd Q ε h x G U₀ q)
  refine sum_le_sum fun i _ => pow_le_pow_left₀ ?_ ?_ 2
  · have := D0.tube_pos hd ε h
    exact sum_nonneg fun _ _ => by positivity
  · refine charge_at hd Q ε h x G U₀ q _ _ (fun z => records L₀ p (c z))
      (major_nonneg hd Q ε h p x w η M hm) hq ?_ (Sum.inl i) ?_ ?_ ?_
    · exact fun _ hz _ hz' => hinj (mem_filter.mp hz).1 (mem_filter.mp hz').1
    · exact fun z hz => hG z (mem_filter.mp hz).1 (mem_filter.mp hz).2.1
    · intro z hz
      rw [extended_union]
      exact footprint_inl L₀ x _ i (mem_filter.mp hz).2.2
    · intro z hz
      have hs := (mem_filter.mp hz).1
      rw [major_clean hd Q ε h p x w η M (c z) (hn z hs) (hc z hs)]
      exact raw_le_radial hd Q ε h p x w η a _ (hn z hs) (ht z hs) (hp z hs)

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
end
