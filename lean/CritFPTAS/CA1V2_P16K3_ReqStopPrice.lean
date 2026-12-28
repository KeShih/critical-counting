import CritFPTAS.CA1V2_P16K3_ReqStopActive
import CritFPTAS.CA1V2_P16K3_ReqPrices
import CritFPTAS.CA1V2_P16K3_ReqStopPaid

/-! Recover the product of selected stops from the prices with reader and
forecast discounts. The factor left over includes all actual matrix tests. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqStop
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K P16K2 P16K2S
open Classical altAgy altAgy.W2 P16K.P3acx altAgyR2 ConcreteD
set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (a : D7.Cover (plan hd Q ε h) p x)
  (H : Fin (x.t+1) → ℝ)
local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "G₀" => (Comp hd Q ε h p x w)
local notation "c₀" => (fun γ : G₀ => List.get C₀ (Subtype.val γ))
local notation "r₀" => (D0.tube hd ε h)
local notation "W₀" => (raised hd Q ε h p x w η H)
local notation "K₀" => (ReqRead.capped hd Q ε h p x w η H)
local notation "q₀" => (ReqRead.price hd Q ε h p x w η a H)

def lifted (c : List (Part d x.t)) (o : P7.Occ x c) : ℝ :=
  Real.exp (r₀ * (((P7.ordered x c).get o).2.1.kappa : ℝ)) * K₀ c o

local notation "V₀" => (lifted hd Q ε h p x w η H)

theorem lifted_nn (c : List (Part d x.t)) (o : P7.Occ x c) : 0 ≤ V₀ c o :=
  mul_nonneg (Real.exp_pos _).le (ReqRead.capped_nn ..)

theorem lifted_stop (c : List (Part d x.t)) (o : P7.Occ x c)
    (ho : selected ((P7.ordered x c).get o)) :
    V₀ c o = W₀ ((P7.ordered x c).get o) := by
  have hs := ho
  simp only [selected, ReqLayout.live, Bool.and_eq_true, decide_eq_true_eq] at hs
  unfold lifted ReqRead.capped
  dsimp only
  rw [if_neg hs.2,if_pos hs.1]
  rfl

def restRows (c : List (Part d x.t)) : ℝ :=
  ∏ o : P7.Occ x c, if selected ((P7.ordered x c).get o) then 1 else V₀ c o

def rest (γ : G₀) : ℝ :=
  r₀ ^ P4cx.degree hd Q ε h p x w γ *
    (outside hd Q ε h p x w η a γ * restRows hd Q ε h p x w η H (c₀ γ)) *
      altCore.cperm hd ε h ^ (sigC hd Q ε h p x w γ).card

theorem rest_nn (γ : G₀) : 0 ≤ rest hd Q ε h p x w η a H γ :=
  mul_nonneg (mul_nonneg (pow_nonneg (D0.tube_pos hd ε h).le _)
    (mul_nonneg (outside_nn ..)
      (prod_nonneg fun _ _ => ite_nonneg zero_le_one (lifted_nn ..))))
    (pow_nonneg (altCore.cperm_pos hd ε h).le _)

theorem price_eq_zero_of_not_nodup (γ : G₀)
    (hbad : ¬(P7.Matrix.darts x (P7.matrixRows x (c₀ γ))).Nodup) :
    q₀ γ = 0 := by
  simp only [ReqRead.price,P4cx.outside,if_neg hbad,norm_zero,mul_zero,zero_mul]

open private CritFPTAS.CA1V2J.P16.P16K3.ReqStop.reassociate from CritFPTAS.CA1V2_P16K3_ReqStopFibre

theorem lifted_product (γ : G₀) :
    P4cx.outside hd Q ε h p x w η a γ * (∏ o, K₀ (c₀ γ) o) =
      outside hd Q ε h p x w η a γ * ∏ o, V₀ (c₀ γ) o := by
  have hl : Real.exp r₀ ^ D8.zGrade (c₀ γ) * (∏ o, K₀ (c₀ γ) o) =
      Real.exp r₀ ^ baseGrade L₀ (c₀ γ) * ∏ o, V₀ (c₀ γ) o := by
    rw [zGrade p x w L₀ (List.get_mem C₀ γ.1),pow_add,mul_assoc,← prod_pow_eq_pow_sum,
      ← prod_mul_distrib]
    refine congrArg (Real.exp r₀ ^ baseGrade L₀ (c₀ γ) * ·) (prod_congr rfl fun i _ => ?_)
    rw [lifted,mul_comm r₀,Real.exp_nat_mul]
  exact CritFPTAS.CA1V2J.P16.P16K3.ReqStop.reassociate _ _ _ _ _ _ _ _ hl

variable (hx : OK (plan hd Q ε h).K ε p x) (α : ℝ)
local notation "β₀" => (ReqLayout.branch hd Q ε h p x w hx)
local notation "H₀" => (charge hd Q ε h p x w η α)
local notation "θ₀" => (Stop.price hd ε)
local notation "u₀" => (menuRate hd ε h α)
local notation "P₀" => (ReqRead.price hd Q ε h p x w η a H₀)
local notation "R₀" => (rest hd Q ε h p x w η a H₀)

include hx in
theorem price_eq (γ : G₀) :
    q₀ γ = activeProduct hd Q ε h p x w η H (c₀ γ) * rest hd Q ε h p x w η a H γ := by
  have hs := product_split (ReqLayout.decorated hd Q ε h p x w hx γ)
    W₀ (V₀ (c₀ γ)) (lifted_stop hd Q ε h p x w η H (c₀ γ))
  unfold ReqRead.price rest activeProduct restRows
  dsimp only
  rw [lifted_product hd Q ε h p x w η a H γ,hs]
  have reorder (r o u z b : ℝ) : r * (o * (u * z)) * b = u * (r * (o * z) * b) := by ac_rfl
  exact reorder _ _ _ _ _

theorem branch_price (hα : 0 < α) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (s : Finset G₀) (ref : G₀)
    (href : ref ∈ s) (hfix : ∀ γ ∈ s, β₀ γ = β₀ ref)
    (u : G₀ → ℝ) (hu : ∀ γ ∈ s, 0 ≤ u γ) :
    ∃ β ∈ s, (∑ γ ∈ s, u γ * P₀ γ) ≤
      (u₀ ^ (ReqLayout.active (c₀ ref)).length * θ₀ ^ totalGap (c₀ ref)) * (u β * R₀ β) := by
  obtain ⟨β,hβ,hmax⟩ := s.exists_max_image (fun γ => u γ * R₀ γ) ⟨ref,href⟩
  have hn := mul_nonneg (hu β hβ) (rest_nn hd Q ε h p x w η a H₀ β)
  have hb := branch_active hd Q ε h p x w η hx α hα hw hs s ref hfix one_pos (Or.inl le_rfl)
  rw [one_mul] at hb
  refine ⟨β,hβ,le_trans ?_ (mul_le_mul_of_nonneg_right hb hn)⟩
  rw [sum_mul]
  refine sum_le_sum fun γ hγ => ?_
  rw [price_eq hd Q ε h p x w η a H₀ hx γ,mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hmax γ hγ) (activeProduct_nn ..)

theorem choose_fibres {X I : Type} (s : Finset X) (b : X → I)
    (f g : X → ℝ) (hf : ∀ t ⊆ s, ∀ z ∈ t, (∀ y ∈ t, b y = b z) →
      ∃ r ∈ t, (∑ y ∈ t, f y) ≤ g r) :
    ∃ t ⊆ s, Set.InjOn b (t : Set X) ∧ (∑ y ∈ s, f y) ≤ ∑ r ∈ t, g r := by
  let T := s.image b
  have hr (i : T) : ∃ r ∈ s, b r = i.val ∧
      (∑ y ∈ s.filter (fun y => b y = i.val), f y) ≤ g r := by
    obtain ⟨z,hz,hb⟩ := mem_image.mp i.property
    obtain ⟨r,hr,hg⟩ := hf _ (filter_subset (fun y => b y = i.val) s) z
      (mem_filter.mpr ⟨hz,hb⟩) fun y hy => (mem_filter.mp hy).2.trans hb.symm
    exact ⟨r,(mem_filter.mp hr).1,(mem_filter.mp hr).2,hg⟩
  choose r h1 h2 h3 using hr
  have hi : Function.Injective r := fun i j he =>
    Subtype.ext ((h2 i).symm.trans ((congrArg b he).trans (h2 j)))
  refine ⟨T.attach.image r, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact h1 i
  · intro y hy z hz he
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    obtain ⟨j,_,rfl⟩ := mem_image.mp hz
    exact congrArg r (Subtype.ext ((h2 i).symm.trans (he.trans (h2 j))))
  · have hmap : ∀ y ∈ s, b y ∈ T := fun y hy => mem_image_of_mem _ hy
    rw [← sum_fiberwise_of_maps_to (g := b) hmap,← sum_attach, sum_image hi.injOn]
    exact sum_le_sum fun i _ => h3 i

def branchBound (γ : G₀) : ℝ :=
  (u₀ ^ (ReqLayout.active (c₀ γ)).length * θ₀ ^ totalGap (c₀ γ)) * R₀ γ

theorem branchBound_nn (hα : 0 < α) (γ : G₀) :
    0 ≤ branchBound hd Q ε h p x w η a α γ :=
  mul_nonneg (mul_nonneg (pow_nonneg (menuRate_nn hd ε h α hα) _)
    (pow_nonneg (Stop.price_pos hd ε).le _)) (rest_nn ..)

theorem totalGap_eq {γ β : G₀} (hbr : β₀ γ = β₀ β) :
    totalGap (c₀ γ) = totalGap (c₀ β) := by
  have hh := ReqLayout.same_queries hd Q ε h p x w hx hbr
  have he (c : List (Part d x.t)) :
      totalGap c = (((ReqLayout.active c).map ReqLayout.query).map Prod.snd).sum := by
    rw [List.map_map,← List.ofFn_getElem_eq_map,Fin.sum_ofFn]
    rfl
  rw [he (c₀ γ),he (c₀ β),hh]

/-- Compress an arbitrary required family to one representative per branch.
The representatives have distinct matrix darts. The result still applies to
an arbitrary nonnegative weight, e.g. a site selector or a cover penalty. -/
theorem branches_price (hα : 0 < α) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (s : Finset G₀)
    (u : G₀ → ℝ) (hu : ∀ γ ∈ s, 0 ≤ u γ) :
    ∃ t ⊆ s, (∀ γ ∈ t, (P7.Matrix.darts x (P7.matrixRows x (c₀ γ))).Nodup) ∧
      Set.InjOn β₀ (t : Set G₀) ∧ (∑ γ ∈ s, u γ * P₀ γ) ≤
        ∑ γ ∈ t, u γ * branchBound hd Q ε h p x w η a α γ := by
  let good := fun γ : G₀ => (P7.Matrix.darts x (P7.matrixRows x (c₀ γ))).Nodup
  let S := s.filter good
  have hsub : S ⊆ s := filter_subset _ _
  let f := fun γ : G₀ => u γ * P₀ γ
  let g := fun γ : G₀ => u γ * branchBound hd Q ε h p x w η a α γ
  have hc (t : Finset G₀) (ht : t ⊆ S) (z : G₀) (hz : z ∈ t)
      (hb : ∀ γ ∈ t, β₀ γ = β₀ z) : ∃ β ∈ t, (∑ γ ∈ t, f γ) ≤ g β := by
    obtain ⟨β,hβ,hsum⟩ := branch_price hd Q ε h p x w η a hx α hα hw hs t z hz hb u
      fun γ hγ => hu γ (hsub (ht hγ))
    refine ⟨β,hβ,hsum.trans_eq ?_⟩
    have hl := ReqLayout.active_length hd Q ε h p x w hx (hb β hβ)
    have hg := totalGap_eq hd Q ε h p x w hx (hb β hβ)
    unfold g branchBound
    rw [hl,hg,mul_left_comm]
  obtain ⟨t,ht,hi,hle⟩ := choose_fibres S β₀ f g hc
  have he : (∑ γ ∈ S, f γ) = ∑ γ ∈ s, f γ := by
    refine sum_subset hsub fun γ hγ hn => ?_
    have hbad : ¬good γ := fun h' => hn (mem_filter.mpr ⟨hγ,h'⟩)
    rw [show f γ = u γ * P₀ γ from rfl,
      price_eq_zero_of_not_nodup hd Q ε h p x w η a H₀ γ hbad,mul_zero]
  exact ⟨t,ht.trans hsub,fun γ hγ => (mem_filter.mp (ht hγ)).2,hi,he.symm.trans_le hle⟩

local notation "α₀" => (D0.Link.alpha hd ε h)
local notation "D₀" => (charge hd Q ε h p x w η α₀)
local notation "χ₀" => (SCB25.KBDTol.χ (D0.tolerance hd ε h))
local notation "U₀" => (Stop.jointUnits hd Q ε h p x (shifted_mark hd) (shifted_slope hd))
local notation "E₀" => (scoreEOf hd Q ε h p x U₀ w η a)

/-- The same affordable time discount applies at every interpolation point.
Only the representatives and their weights depend on the chosen subfamily. -/
theorem branches_exist (hw : (x.P.bareRun w).isSome) (hs : SampleGood hd Q ε h p x η) :
    ∃ K : Fin (x.t+1) → ℝ, (∀ i, 0 ≤ K i) ∧ (∑ i, K i ≤ χ₀ * E₀ / 32) ∧
      ∀ v ∈ InterpLog.tube (L₀).K.rv, ∀ s : Finset G₀, ∀ u : G₀ → ℝ, (∀ γ ∈ s, 0 ≤ u γ) →
        ∃ t ⊆ s, (∀ γ ∈ t, (P7.Matrix.darts x (P7.matrixRows x (c₀ γ))).Nodup) ∧
          Set.InjOn β₀ (t : Set G₀) ∧
          (∑ γ ∈ s, u γ * NormCX.mass hd Q ε h p x v w η a K γ) ≤
            ∑ γ ∈ t, u γ * branchBound hd Q ε h p x w η a α₀ γ := by
  have ht : 1 ≤ x.t := hx.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨X,hX,hbudget,hprice⟩ := ReqRead.prices_exist hd Q ε h p x w η a hx.1 ht hw hs.1
  have hn : ∀ i, 0 ≤ D₀ i := charge_nn hd Q ε h p x w η α₀
  refine ⟨D₀ + X,fun i => add_nonneg (hn i) (hX i),?_,?_⟩
  · simp only [Pi.add_apply,sum_add_distrib]
    exact (add_le_add (charge_paid hd Q ε h p x w η a) hbudget).trans_eq (by ring)
  · intro v hv s u hu
    obtain ⟨t,ht,hdarts,hi,hbound⟩ :=
      branches_price hd Q ε h p x w η a hx α₀ (LinkSum.alpha_pos hd ε h) hw hs s u hu
    exact ⟨t,ht,hdarts,hi,le_trans (sum_le_sum fun γ hγ =>
      mul_le_mul_of_nonneg_left (hprice D₀ hn v hv γ) (hu γ hγ)) hbound⟩

end CritFPTAS.CA1V2J.P16.P16K3.ReqStop

end
