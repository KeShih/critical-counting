import CritFPTAS.CA1V2_P16K3_ReqStopColumn
import CritFPTAS.CA1V2_P16K3_ReqPrefix

/-! A distinguished Z4 stop consumes its prepaid column once. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqStop
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SCProb Predict P16 P16K P16K2 P16K2S
open altAgy altAgy.W2 P16K.P3acx SC.Words D4 altAgyR2 ReqRead.Kernel
open AH.N.RD8S (slotL)
open LinkForm (stopRow spans)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (α : ℝ)
local notation "L₀" => (plan hd Q ε h)
local notation "ν₀" => (D0.tube hd ε h)
local notation "s₀" => (D0.small hd ε)
local notation "θ₀" => (Stop.price hd ε)
local notation "H₀" => (charge hd Q ε h p x w η α)
local notation "B₀" => (prefixRate hd ε h α)
local notation "V₀" => (prefixFee hd Q ε h p x w η α)
local notation "P₀" => (prefixPrice hd Q ε h p x w η α)
local notation "O₀" => (prefixOK hd Q ε h x w)

open private gapSpans span_price front_shape slotFee slotFee_nn slotFee_sum
  slotFee_le slotTerms from CritFPTAS.CA1V2_P16K3_ReqPrefix
local notation "F₀" => (slotFee hd Q ε h p x w η α)
local notation "I₀" => (incidence hd Q ε h p x w)
local notation "Z₀" => (stopLive hd Q ε h p x w η)
variable (G : Finset (CanonPart d x.t)) (j₀ i₀ : ℕ)

def stopSelected (I : Part d x.t) : Prop :=
  ∃ q, (ReqLayout.front I)[j₀]? = some q ∧ q.1.pos = i₀ ∧ Z₀ (I.recd,q)

def stopMasked (I : Part d x.t) : ℝ :=
  ∏ i : Fin (ReqLayout.front I).length,
    let q := (ReqLayout.front I).get i
    if i.val = j₀ then Real.exp (ν₀ * q.1.kappa) * I₀ G (I.recd,q)
    else V₀ I.recd q

local notation "M₀" => (stopMasked hd Q ε h p x w η α G j₀)
local notation "D₀" => (stopSelected hd Q ε h p x w η j₀ i₀)

theorem stopMasked_nn (I : Part d x.t) : 0 ≤ M₀ I :=
  prod_nonneg fun _ _ => ite_nonneg
    (mul_nonneg (Real.exp_pos _).le (sum_nonneg fun _ _ => ReqRead.edgePrice_nn ..))
    (prefixFee_nn ..)

variable {X : Type*}
variable {V : ℕ → ℝ}

theorem maskedSum (hV : StopColumn hd Q ε h p x w η G V) (hα : 0 < α)
    (hw : (x.P.bareRun w).isSome) (hs : SampleGood hd Q ε h p x η)
    (S : Finset X) (f : X → Part d x.t)
    (hi : Set.InjOn (fun y => ReqLayout.front (f y)) (S : Set X)) (j : ℕ) (xs : List ℕ)
    (hS : ∀ y ∈ S, O₀ (f y) ∧ (f y).recd.base.tmark = j ∧ (f y).recd.base.strPiv = xs)
    (hmk : ∀ y ∈ S, D₀ (f y)) :
    (∑ y ∈ S, M₀ (f y)) ≤
      V i₀ * (B₀ ^ xs.length * Real.exp (-4 * s₀ * (P12.gaps j xs).sum)) := by
  rcases S.eq_empty_or_nonempty with hS'|⟨u,hu⟩
  · rw [hS',sum_empty]
    exact mul_nonneg (hV.1 i₀) (mul_nonneg
      (pow_nonneg (zero_le_one.trans (prefixRate_one ..)) _) (Real.exp_pos _).le)
  let T := gapSpans j xs
  let r (y : X) := ReqLayout.front (f y)
  have hor (y : X) (hy : y ∈ S) :
      List.Forall₂ (fun ij q => q ∈ D4.stopped L₀ x w ij) T (r y) :=
    front_shape hd Q ε h x w (hS y hy).1 (hS y hy).2.1 (hS y hy).2.2
  have he (y : X) (hy : y ∈ S) : T = spans (f y) := by
    rw [spans,(hS y hy).2.1,(hS y hy).2.2]
    rfl
  let pick (y : X) (i : Fin T.length) := if hy : y ∈ S then
      (r y)[i.val]'((hor y hy).length_eq ▸ i.isLt)
    else (r u)[i.val]'((hor u hu).length_eq ▸ i.isLt)
  have get (y : X) (hy : y ∈ S) : r y = List.ofFn (pick y) := by
    apply List.ext_getElem
    · rw [List.length_ofFn]; exact (hor y hy).length_eq.symm
    · intro i h₁ h₂
      rw [List.getElem_ofFn]
      simp only [pick,dif_pos hy]
  have hm (y : X) (hy : y ∈ S) (i : Fin T.length) :
      pick y i ∈ D4.stopped L₀ x w (T.get i) := by
    rw [show pick y i = (r y)[i.val]'((hor y hy).length_eq ▸ i.isLt) from dif_pos hy]
    exact (hor y hy).get i.isLt _
  let code := fun y i => (pick y i).1.term
  have hl : j₀ < T.length := by
    obtain ⟨q,hq,_⟩ := hmk u hu
    rw [(hor u hu).length_eq]
    exact (List.getElem?_eq_some_iff.mp hq).choose
  let k : Fin T.length := ⟨j₀,hl⟩
  let M := fun i : Fin T.length => if i = k then ({CTerm.z4} : Finset CTerm)
    else slotTerms x w (T.get i)
  let U := fun (i : Fin T.length) (t : CTerm) => if i = k then
    θ₀ ^ ((T.get i).2 - (T.get i).1) else F₀ (f u).recd (T.get i) t
  have hn (i : Fin T.length) (t : CTerm) : 0 ≤ U i t :=
    ite_nonneg (pow_nonneg (Stop.price_pos ..).le _) (slotFee_nn ..)
  have hcode : Set.InjOn code (S : Set X) := by
    intro y hy z hz heq
    apply hi hy hz
    change r y = r z
    rw [get y hy,get z hz]
    exact congrArg List.ofFn (funext fun i =>
      ReqLayout.stopped_injective (hm y hy i) (hm z hz i) (congrFun heq i))
  let W := fun y (i : Fin T.length) => if i.val = j₀ then
    Real.exp (ν₀ * (pick y i).1.kappa) * I₀ G ((f y).recd,pick y i)
    else V₀ (f y).recd (pick y i)
  have hW (y : X) (i : Fin T.length) : 0 ≤ W y i :=
    ite_nonneg (mul_nonneg (Real.exp_pos _).le (sum_nonneg fun _ _ => ReqRead.edgePrice_nn ..))
      (prefixFee_nn ..)
  have hp (y : X) (hy : y ∈ S) (i : Fin T.length) :
      code y i ∈ M i ∧ W y i ≤ (if i = k then V i₀ else 1) * U i (code y i) := by
    have hi' : T.get i ∈ spans (f y) := by rw [← he y hy]; exact List.get_mem _ _
    by_cases hik : i = k
    · subst i
      obtain ⟨q,hq,hqpos,hqlive⟩ := hmk y hy
      have hq' : pick y k = q := by
        rw [show pick y k = (r y)[k.val]'((hor y hy).length_eq ▸ k.isLt) from dif_pos hy]
        exact (List.getElem?_eq_some_iff.mp hq).choose_spec
      simp only [M,U,W,code,if_true,show k.val = j₀ from rfl,mem_singleton,hq']
      refine ⟨hqlive.2.2.1,?_⟩
      have hb := hV.2.2 _ hqlive
      have hgap : D5.stopGap (f y).recd.base (T.get k).1 = (T.get k).2 - (T.get k).1 :=
        (stopGap_of_pairwise (a := (T.get k).1) (b := (T.get k).2) (hS y hy).1.2.1 hi').1
      have hqk := hm y hy k
      rw [hq'] at hqk
      obtain ⟨_,hpos,_⟩ := P7K.S4c.stopped_data L₀ x w hqk
      have hp' : D5.stopGap (f y).recd.base q.1.pos = (T.get k).2-(T.get k).1 := by
        rw [hpos,hgap]
      dsimp only at hb
      rw [hp',hqpos] at hb
      exact hb
    have hn' : i.val ≠ j₀ := fun e => hik (Fin.ext e)
    simp only [W,M,U,if_neg hik,if_neg hn',one_mul]
    exact slotFee_le hd Q ε h p x w η α (hS y hy).1
      ((hS y hy).2.2.trans (hS u hu).2.2.symm) ((hS y hy).2.1.trans (hS u hu).2.1.symm)
      hi' (hm y hy i)
  have hv (i : Fin T.length) : (∑ t ∈ M i, U i t) ≤ B₀ * θ₀ ^ ((T.get i).2 - (T.get i).1) := by
    by_cases hik : i = k
    · simp only [M,U,if_pos hik,sum_singleton]
      exact le_mul_of_one_le_left (pow_nonneg (Stop.price_pos ..).le _) (prefixRate_one ..)
    simp only [M,U,if_neg hik]
    have hi' : T.get i ∈ spans (f u) := by rw [← he u hu]; exact List.get_mem _ _
    exact slotFee_sum hd Q ε h p x w η α hα hw hs (hS u hu).1 hi'
  let out (t : Fin T.length → CTerm) := ∏ i, U i (t i)
  refine le_trans (b := ∑ y ∈ S, V i₀ * out (code y)) (sum_le_sum fun y hy => ?_) ?_
  · have hprice : M₀ (f y) = ∏ i, W y i := by
      rw [stopMasked,← (finCongr (hor y hy).length_eq).prod_comp]
      refine prod_congr rfl fun i _ => ?_
      simp only [W,pick,dif_pos hy]
      rfl
    have hsl := prod_le_prod₀ (s := (univ : Finset (Fin T.length)))
      (fun i _ => hW y i) (fun i _ => (hp y hy i).2)
    rw [prod_mul_distrib,prod_ite_eq' univ k (fun _ => V i₀),if_pos (mem_univ _)] at hsl
    rw [hprice]
    exact hsl
  rw [← mul_sum,← span_price hd ε h α j xs]
  refine mul_le_mul_of_nonneg_left ?_ (hV.1 _)
  refine le_trans ?_ (prod_le_prod₀ (s := (univ : Finset (Fin T.length)))
    (fun i _ => sum_nonneg (s := M i) (f := U i) fun t _ => hn i t) (fun i _ => hv i))
  rw [prod_univ_sum M U,← sum_image hcode]
  apply sum_le_sum_of_subset_of_nonneg
  · intro t ht
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
    exact Fintype.mem_piFinset.mpr fun i => (hp y hy i).1
  · exact fun t _ _ => prod_nonneg fun i _ => hn i _

theorem maskedProfile (hV : StopColumn hd Q ε h p x w η G V) (hα : 0 < α) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (S : Finset X) (f : X → Part d x.t)
    (hi : Set.InjOn (fun y => ReqLayout.front (f y)) (S : Set X)) (j : ℕ)
    {k l H : ℕ} {z : P12.Profile d} (hz : z ∈ P12.profiles hd ε h k l H)
    (hS : ∀ y ∈ S, O₀ (f y) ∧ (f y).recd.base.tmark = j ∧ P12.FitsProfile (f y) z)
    (hmk : ∀ y ∈ S, D₀ (f y)) :
    (∑ y ∈ S, M₀ (f y)) ≤ V i₀ * (B₀ ^ k * Real.exp (-4 * s₀ * H)) := by
  rcases S.eq_empty_or_nonempty with hS'|⟨u,hu⟩
  · rw [hS',sum_empty]
    exact mul_nonneg (hV.1 _) (mul_nonneg (pow_nonneg (zero_le_one.trans (prefixRate_one ..)) _) (Real.exp_pos _).le)
  have hi' (a b : List ℕ) (ha : (a ++ [j]).Pairwise (· < ·))
      (hb : (b ++ [j]).Pairwise (· < ·)) (he : P12.gaps j a = P12.gaps j b) : a = b := by
    induction a generalizing b with
    | nil => cases b <;> simp [P12.gaps] at he ⊢
    | cons a ys ih =>
      cases b with
      | nil => simp [P12.gaps] at he
      | cons b bs =>
        have h₁ := (P12.gaps_spec j _ ha).2.2
        have h₂ := (P12.gaps_spec j _ hb).2.2
        simp only [List.cons_append,List.pairwise_cons] at ha hb
        have h₃ := ha.1 j (by simp)
        have h₄ := hb.1 j (by simp)
        rw [he,h₂] at h₁
        simp only [List.head?_cons,Option.getD_some] at h₁
        exact congrArg₂ List.cons (by omega) (ih bs ha.2 hb.2 (List.cons.inj he).2)
  let r := fun y => (f y).recd.base.strPiv
  have hsort (y : X) (hy : y ∈ S) : (r y ++ [j]).Pairwise (· < ·) := by
    rw [← (hS y hy).2.1]
    exact (hS y hy).1.2.1
  have hgap (y : X) (hy : y ∈ S) : P12.gaps j (r y) = List.ofFn z.2.2.2.1 := by
    rw [← (hS y hy).2.1]
    exact (hS y hy).2.2.2.symm
  refine (maskedSum hd Q ε h p x w η α G j₀ i₀ hV hα hw hs S f hi j (r u)
    (fun y hy => ⟨(hS y hy).1,(hS y hy).2.1,hi' _ _ (hsort y hy) (hsort u hu)
      ((hgap y hy).trans (hgap u hu).symm)⟩) hmk).trans (mul_le_mul_of_nonneg_left ?_ (hV.1 _))
  have hlen := (P12.gaps_spec j _ (hsort u hu)).1
  rw [hgap u hu,List.length_ofFn] at hlen
  simp only [P12.profiles,mem_sigma,mem_range] at hz
  obtain ⟨hk,_,_,_,hdesc⟩ := hz
  have hg : ∑ i, z.2.2.2.1 i = H := by
    split at hdesc
    · rename_i he
      exact he.2.2
    · exact (notMem_empty _ hdesc).elim
  rw [hgap u hu,List.sum_ofFn,hg,← hlen]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (prefixRate_one ..) hk.le) (Real.exp_pos _).le

theorem maskedWeightedProfile (hV : StopColumn hd Q ε h p x w η G V) (hα : 0 < α) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (S : Finset X) (f : X → Part d x.t)
    (F : X → ℝ) (hF : ∀ y ∈ S, 0 ≤ F y)
    {K : ℝ} (hK : 0 ≤ K) (j : ℕ)
    {k l H : ℕ} {z : P12.Profile d} (hz : z ∈ P12.profiles hd ε h k l H)
    (hS : ∀ y ∈ S, O₀ (f y) ∧ (f y).recd.base.tmark = j ∧ P12.FitsProfile (f y) z)
    (hmk : ∀ y ∈ S, D₀ (f y))
    (hf : ∀ t ∈ S.image (fun y => ReqLayout.front (f y)),
      (∑ y ∈ S.filter (fun y => ReqLayout.front (f y) = t), F y) ≤ K) :
    (∑ y ∈ S, F y * M₀ (f y)) ≤
      K * (V i₀ * (B₀ ^ k * Real.exp (-4 * s₀ * H))) := by
  let r := fun y => ReqLayout.front (f y)
  let T := S.image r
  let W := fun y => M₀ (f y)
  rcases S.eq_empty_or_nonempty with he | ⟨y₀,hy₀⟩
  · rw [he,sum_empty]
    exact mul_nonneg hK (mul_nonneg (hV.1 _) (mul_nonneg (pow_nonneg (zero_le_one.trans (prefixRate_one ..)) _)
      (Real.exp_pos _).le))
  have hex (l : List (D4.Inc d)) :
      ∃ y ∈ S, l ∈ T → r y = l ∧ ∀ z ∈ S.filter (fun z => r z = l), W z ≤ W y := by
    by_cases hl : l ∈ T
    · obtain ⟨z,hz,hzl⟩ := mem_image.mp hl
      obtain ⟨y,hy,he⟩ := exists_max_image (S.filter fun z => r z = l) W
        ⟨z,mem_filter.mpr ⟨hz,hzl⟩⟩
      exact ⟨y,(mem_filter.mp hy).1,fun _ => ⟨(mem_filter.mp hy).2,he⟩⟩
    · exact ⟨y₀,hy₀,fun h => (hl h).elim⟩
  choose R hR hR' using hex
  have hi : Set.InjOn (fun l => r (R l)) (T : Set (List (D4.Inc d))) := by
    intro l hl k hk e
    exact (hR' l hl).1.symm.trans (e.trans (hR' k hk).1)
  have hsum := maskedProfile hd Q ε h p x w η α G j₀ i₀ hV hα hw hs T (fun l => f (R l)) hi
    j hz (fun l _ => hS _ (hR l)) (fun l _ => hmk _ (hR l))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum hK)
  rw [← sum_fiberwise_of_maps_to (s := S) (t := T) (g := r)
    (fun i hi => mem_image_of_mem _ hi),mul_sum]
  refine sum_le_sum fun l hl => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hf l hl) (stopMasked_nn ..))
  rw [sum_mul]
  exact sum_le_sum fun y hy => mul_le_mul_of_nonneg_left
    ((hR' l hl).2 y hy) (hF y (mem_filter.mp hy).1)

def stopLag (z : P12.Profile d) (j₀ : ℕ) := ((List.ofFn z.2.2.2.1).drop j₀).sum

private theorem suffix_lag (m : ℕ) (xs : List ℕ) (ho : (xs ++ [m]).Pairwise (· < ·))
    {i : ℕ} (hi : i < (gapSpans m xs).length) :
    ((gapSpans m xs)[i]).1 + ((P12.gaps m xs).drop i).sum = m := by
  induction xs generalizing i with
  | nil => simp [gapSpans] at hi
  | cons a xs ih =>
    cases i with
    | zero =>
      have h₁ := (P12.gaps_spec m _ ho).2.2
      have h₂ := (List.pairwise_cons.mp (show (a :: (xs ++ [m])).Pairwise (· < ·) from ho)).1
        m (by simp)
      rw [List.drop_zero,h₁]
      cases xs <;> simp [gapSpans] <;> omega
    | succ i =>
      have h₁ := (List.pairwise_cons.mp (show (a :: (xs ++ [m])).Pairwise (· < ·) from ho)).2
      cases xs with
      | nil => simp [gapSpans] at hi
      | cons b bs =>
        simp only [gapSpans,List.tail_cons,List.cons_append,List.zip_cons_cons,List.length_cons,
          Nat.succ_lt_succ_iff] at hi
        simpa only [gapSpans,List.tail_cons,List.cons_append,List.zip_cons_cons,
          List.getElem_cons_succ,P12.gaps,List.drop_succ_cons] using ih h₁ (i := i) hi

theorem stopLag_eq {I : Part d x.t} {z : P12.Profile d}
    (ho : O₀ I) (hm : D₀ I) (hp : P12.FitsProfile I z) :
    i₀ + stopLag z j₀ = I.recd.base.tmark := by
  obtain ⟨q,hq,hpos,_⟩ := hm
  obtain ⟨hj,hq'⟩ := List.getElem?_eq_some_iff.mp hq
  have hs : j₀ < (spans I).length := by rw [ho.1.length_eq]; exact hj
  have hx : (ReqLayout.front I)[j₀] ∈ D4.stopped L₀ x w ((spans I)[j₀]) := ho.1.get hs hj
  rw [hq'] at hx
  obtain ⟨_,he,_⟩ := P7K.S4c.stopped_data L₀ x w hx
  rw [← hpos,he,stopLag,hp.2]
  exact suffix_lag _ _ ho.2.1 hs

/-- Extend the issuer column by zero beyond the translated profile. -/
def shiftedBid (V : ℕ → ℝ) (z : P12.Profile d) (j m : ℕ) :=
  if stopLag z j ≤ m then V (m - stopLag z j) else 0

theorem shiftedBid_nn (hV : StopColumn hd Q ε h p x w η G V)
    (z : P12.Profile d) (j m : ℕ) : 0 ≤ shiftedBid V z j m :=
  ite_nonneg (hV.1 _) le_rfl

theorem shiftedBid_eq {I : Part d x.t} {z : P12.Profile d}
    (ho : O₀ I) (hm : D₀ I) (hp : P12.FitsProfile I z) :
    shiftedBid V z j₀ I.recd.base.tmark = V i₀ := by
  rw [shiftedBid,← stopLag_eq hd Q ε h p x w η j₀ i₀ ho hm hp,
    if_pos (Nat.le_add_left _ _),Nat.add_sub_cancel]

theorem shiftedBid_sq (hV : StopColumn hd Q ε h p x w η G V)
    (z : P12.Profile d) (j : ℕ) :
    (∑ i ∈ range (x.t+1), shiftedBid V z j i ^ 2) ≤ stopCoef hd ε h * G.card := by
  let a := stopLag z j
  let T := (range (x.t+1)).filter (fun i => a ≤ i)
  let f := fun i => i - a
  have hinj : Set.InjOn f (T : Set ℕ) := by
    intro i hi k hk e
    have hi' := (mem_filter.mp hi).2
    have hk' := (mem_filter.mp hk).2
    dsimp only [f] at e
    omega
  have hsub : T.image f ⊆ range (x.t+1) := by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr ((Nat.sub_le _ _).trans_lt (mem_range.mp (mem_filter.mp hk).1))
  refine le_trans ?_ hV.2.1
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _))
  rw [sum_image hinj]
  dsimp only [T]
  rw [sum_filter]
  refine sum_le_sum fun i _ => ?_
  by_cases h : stopLag z j ≤ i <;> simp [a,f,shiftedBid,h]
end CritFPTAS.CA1V2J.P16.P16K3.ReqStop
end
