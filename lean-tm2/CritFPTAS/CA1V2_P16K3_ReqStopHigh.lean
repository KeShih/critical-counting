import CritFPTAS.CA1V2_P16K3_ReqPrefixActual
import CritFPTAS.CA1V2_P16K3_ReqStopMasked

/-! A common majorant for the stop fees. Only the distinguished stop
uses the column estimate. Every remaining fee is bounded pointwise. -/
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
local notation "C₀" => (stopChange hd ε h)

def highFee (J : IRec2 d) (q : D4.Inc d) :=
  if q.1.term = .z4 then C₀ * θ₀ ^ (D5.stopGap J.base q.1.pos)
  else V₀ J q
local notation "U₀" => (highFee hd Q ε h p x w η α)

def highPrefix (I : Part d x.t) := ((ReqLayout.front I).map (U₀ I.recd)).prod
local notation "R₀" => (highPrefix hd Q ε h p x w η α)

theorem stopChange_pos : 0 < C₀ := by
  have hp : 0 < CetaZ8 hd ε (CgZ4 hd ε) := by
    have hη := etaZ8_pos hd ε
    unfold CetaZ8
    positivity
  have hz : 0 < ReqRead.zRadius hd ε h 0 := by
    have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
    have hc : 0 < Cz4All hd ε h := lt_of_lt_of_le (by norm_num) (Cz4All_ge_eight ..)
    unfold ReqRead.zRadius
    exact mul_pos (mul_pos (by linarith only [hd']) (mul_pos hp hc)) (Real.exp_pos _)
  unfold stopChange
  exact mul_pos (Real.exp_pos _) (mul_pos (mul_pos (Real.exp_pos _) hz)
    (inv_pos.mpr (ReqRead.rate_pos ..)))

theorem highFee_nn (J : IRec2 d) (q : D4.Inc d) : 0 ≤ U₀ J q :=
  ite_nonneg (mul_nonneg (stopChange_nn ..) (pow_nonneg (Stop.price_pos ..).le _))
    (prefixFee_nn ..)

theorem highPrefix_nn (I : Part d x.t) : 0 ≤ R₀ I := by
  refine List.prod_nonneg fun v hv => ?_
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hv
  exact highFee_nn ..

theorem prefixFee_le_high (I : Part d x.t) (ho : O₀ I) {q : D4.Inc d}
    (hq : q ∈ ReqLayout.front I) : V₀ I.recd q ≤ U₀ I.recd q := by
  by_cases hz : q.1.term = .z4
  · obtain ⟨ij,_,hm⟩ := P7K.S3w.forall₂_mem ho.1 hq
    obtain ⟨_,hp,_⟩ := P7K.S4c.stopped_data L₀ x w hm
    rw [highFee,if_pos hz,prefixFee,if_pos hz]
    refine (stopChange_row hd Q ε h p x w I.recd hm hz).trans ?_
    rw [hp,Stop.price_eq hd ε h,Stop.tilt,← Real.exp_nat_mul]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      have h₀ := mul_nonneg (D0.small_pos hd h).le
        (Nat.cast_nonneg (α := ℝ) (D5.stopGap I.recd.base ij.1))
      linarith only [h₀])) (stopChange_nn ..)
  simp [highFee,hz]

theorem prefixPrice_le_high (I : Part d x.t) (ho : O₀ I) : P₀ I ≤ R₀ I := by
  rw [prefixPrice,highPrefix,← List.ofFn_getElem_eq_map,Fin.prod_ofFn,
    ← List.ofFn_getElem_eq_map,Fin.prod_ofFn]
  exact prod_le_prod₀ (fun _ _ => prefixFee_nn ..)
    fun j _ => prefixFee_le_high hd Q ε h p x w η α I ho (List.get_mem _ j)

private theorem highSlot {I : Part d x.t} (ho : O₀ I) {J : IRec2 d}
    (hp : I.recd.base.strPiv = J.base.strPiv)
    (ht : I.recd.base.tmark = J.base.tmark)
    {ij : D4.Span} (hi : ij ∈ spans I) {q : D4.Inc d}
    (hq : q ∈ D4.stopped L₀ x w ij) :
    q.1.term ∈ slotTerms x w ij ∧ U₀ I.recd q ≤ F₀ J ij q.1.term := by
  obtain ⟨hm,hv⟩ := slotFee_le hd Q ε h p x w η α ho hp ht hi hq
  refine ⟨hm,?_⟩
  by_cases hz : q.1.term = .z4
  · have hg := (stopGap_of_pairwise (a := ij.1) (b := ij.2) ho.2.1 hi).1
    obtain ⟨_,hpos,_⟩ := P7K.S4c.stopped_data L₀ x w hq
    simp only [highFee,slotFee,if_pos hz,hpos,hg,le_refl]
  rw [highFee,if_neg hz]
  exact hv

variable {X : Type*}

theorem highSum (hα : 0 < α) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (S : Finset X) (f : X → Part d x.t)
    (hi : Set.InjOn (fun y => ReqLayout.front (f y)) (S : Set X)) (j : ℕ) (xs : List ℕ)
    (hS : ∀ y ∈ S, O₀ (f y) ∧ (f y).recd.base.tmark = j ∧ (f y).recd.base.strPiv = xs) :
    (∑ y ∈ S, R₀ (f y)) ≤ B₀ ^ xs.length * Real.exp (-4 * s₀ * (P12.gaps j xs).sum) := by
  rcases S.eq_empty_or_nonempty with hS'|⟨u,hu⟩
  · rw [hS',sum_empty]
    exact mul_nonneg (pow_nonneg (zero_le_one.trans (prefixRate_one ..)) _) (Real.exp_pos _).le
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
  let M := fun i : Fin T.length => slotTerms x w (T.get i)
  let V := fun i : Fin T.length => F₀ (f u).recd (T.get i)
  have hcode : Set.InjOn code (S : Set X) := by
    intro y hy z hz heq
    apply hi hy hz
    change r y = r z
    rw [get y hy,get z hz]
    exact congrArg List.ofFn (funext fun i =>
      ReqLayout.stopped_injective (hm y hy i) (hm z hz i) (congrFun heq i))
  have hp (y : X) (hy : y ∈ S) (i : Fin T.length) :
      code y i ∈ M i ∧ U₀ (f y).recd (pick y i) ≤ V i (code y i) := by
    have hi' : T.get i ∈ spans (f y) := by rw [← he y hy]; exact List.get_mem _ _
    exact highSlot hd Q ε h p x w η α (hS y hy).1
      ((hS y hy).2.2.trans (hS u hu).2.2.symm) ((hS y hy).2.1.trans (hS u hu).2.1.symm)
      hi' (hm y hy i)
  have hv (i : Fin T.length) : (∑ t ∈ M i, V i t) ≤ B₀ * θ₀ ^ ((T.get i).2 - (T.get i).1) := by
    have hi' : T.get i ∈ spans (f u) := by rw [← he u hu]; exact List.get_mem _ _
    exact slotFee_sum hd Q ε h p x w η α hα hw hs (hS u hu).1 hi'
  rw [← span_price hd ε h α j xs]
  refine le_trans ?_ (prod_le_prod₀ (s := (univ : Finset (Fin T.length)))
    (fun i _ => sum_nonneg (s := M i) (f := V i) fun t _ => slotFee_nn ..) (fun i _ => hv i))
  rw [prod_univ_sum M V]
  let out (t : Fin T.length → CTerm) := ∏ i, V i (t i)
  refine le_trans (b := ∑ y ∈ S, out (code y)) (sum_le_sum fun y hy => ?_) ?_
  · change ((r y).map (U₀ (f y).recd)).prod ≤ _
    rw [get y hy,List.map_ofFn,List.prod_ofFn]
    exact prod_le_prod₀ (fun i _ => highFee_nn ..) (fun i _ => (hp y hy i).2)
  · rw [← sum_image hcode]
    apply sum_le_sum_of_subset_of_nonneg
    · intro t ht
      obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
      exact Fintype.mem_piFinset.mpr fun i => (hp y hy i).1
    · exact fun t _ _ => prod_nonneg fun i _ => slotFee_nn ..

/-- Profile version. No condition on the outgoing terminal channel or
on the number of terminal roles is used. -/
theorem highProfile (hα : 0 < α) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (S : Finset X) (f : X → Part d x.t)
    (hi : Set.InjOn (fun y => ReqLayout.front (f y)) (S : Set X)) (j : ℕ)
    {k l G : ℕ} {z : P12.Profile d} (hz : z ∈ P12.profiles hd ε h k l G)
    (hS : ∀ y ∈ S, O₀ (f y) ∧ (f y).recd.base.tmark = j ∧ P12.FitsProfile (f y) z) :
    (∑ y ∈ S, R₀ (f y)) ≤ B₀ ^ k * Real.exp (-4 * s₀ * G) := by
  rcases S.eq_empty_or_nonempty with hS'|⟨u,hu⟩
  · rw [hS',sum_empty]
    exact mul_nonneg (pow_nonneg (zero_le_one.trans (prefixRate_one ..)) _) (Real.exp_pos _).le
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
  refine (highSum hd Q ε h p x w η α hα hw hs S f hi j (r u)
    (fun y hy => ⟨(hS y hy).1,(hS y hy).2.1,hi' _ _ (hsort y hy) (hsort u hu)
      ((hgap y hy).trans (hgap u hu).symm)⟩)).trans ?_
  have hlen := (P12.gaps_spec j _ (hsort u hu)).1
  rw [hgap u hu,List.length_ofFn] at hlen
  simp only [P12.profiles,mem_sigma,mem_range] at hz
  obtain ⟨hk,_,_,_,hdesc⟩ := hz
  have hg : ∑ i, z.2.2.2.1 i = G := by
    split at hdesc
    · rename_i he
      exact he.2.2
    · exact (notMem_empty _ hdesc).elim
  rw [hgap u hu,List.sum_ofFn,hg,← hlen]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ (prefixRate_one ..) hk.le) (Real.exp_pos _).le

/-- Group by the ordered prefix of stops, bounding residual choices
on each fibre before paying for the prefix. -/
theorem highWeightedProfile (hα : 0 < α) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (S : Finset X) (f : X → Part d x.t)
    (F : X → ℝ) (hF : ∀ y ∈ S, 0 ≤ F y)
    {K : ℝ} (hK : 0 ≤ K) (j : ℕ)
    {k l G : ℕ} {z : P12.Profile d} (hz : z ∈ P12.profiles hd ε h k l G)
    (hS : ∀ y ∈ S, O₀ (f y) ∧ (f y).recd.base.tmark = j ∧ P12.FitsProfile (f y) z)
    (hf : ∀ t ∈ S.image (fun y => ReqLayout.front (f y)),
      (∑ y ∈ S.filter (fun y => ReqLayout.front (f y) = t), F y) ≤ K) :
    (∑ y ∈ S, F y * R₀ (f y)) ≤
      K * (B₀ ^ k * Real.exp (-4 * s₀ * G)) := by
  let r := fun y => ReqLayout.front (f y)
  let T := S.image r
  let W := fun y => R₀ (f y)
  rcases S.eq_empty_or_nonempty with he | ⟨y₀,hy₀⟩
  · rw [he,sum_empty]
    exact mul_nonneg hK (mul_nonneg (pow_nonneg (zero_le_one.trans (prefixRate_one ..)) _)
      (Real.exp_pos _).le)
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
  have hsum := highProfile hd Q ε h p x w η α hα hw hs T (fun l => f (R l)) hi
    j hz (fun l _ => hS _ (hR l))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum hK)
  rw [← sum_fiberwise_of_maps_to (s := S) (t := T) (g := r)
    (fun i hi => mem_image_of_mem _ hi),mul_sum]
  refine sum_le_sum fun l hl => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hf l hl) (highPrefix_nn ..))
  rw [sum_mul]
  exact sum_le_sum fun y hy => mul_le_mul_of_nonneg_left
    ((hR' l hl).2 y hy) (hF y (mem_filter.mp hy).1)

local notation "I₀" => (incidence hd Q ε h p x w)
variable (G : Finset (CanonPart d x.t)) (j₀ i₀ : ℕ) {V : ℕ → ℝ}
local notation "M₀" => (stopMasked hd Q ε h p x w η α G j₀)

theorem stopHigh (hV : StopColumn hd Q ε h p x w η G V) (I : Part d x.t) (ho : O₀ I)
    (hj : stopSelected hd Q ε h p x w η j₀ i₀ I) :
    M₀ I * C₀ ≤ V i₀ * R₀ I := by
  obtain ⟨q,hq,hpos,hl⟩ := hj
  obtain ⟨hlen,hget⟩ := List.getElem?_eq_some_iff.mp hq
  let T := ReqLayout.front I
  let k : Fin T.length := ⟨j₀,hlen⟩
  let W (j : Fin T.length) :=
    if j.val = j₀ then Real.exp (ν₀ * (T.get j).1.kappa) * I₀ G (I.recd,T.get j)
    else V₀ I.recd (T.get j)
  have hW (j : Fin T.length) : 0 ≤ W j :=
    ite_nonneg (mul_nonneg (Real.exp_pos _).le (sum_nonneg fun _ _ => ReqRead.edgePrice_nn ..))
      (prefixFee_nn ..)
  have hm (j : Fin T.length) :
      W j * (if j = k then C₀ else 1) ≤
        (if j = k then V i₀ else 1) * U₀ I.recd (T.get j) := by
    by_cases hjk : j = k
    · subst j
      have hq' : T.get k = q := hget
      have hz : q.1.term = .z4 := hl.2.2.1
      simp only [W,show k.val = j₀ from rfl,hq',if_true,highFee,if_pos hz]
      rw [← hpos]
      have hb := hV.2.2 _ hl
      dsimp only at hb
      refine (mul_le_mul_of_nonneg_right hb (stopChange_nn hd ε h)).trans_eq ?_
      ring
    have hn : j.val ≠ j₀ := fun he => hjk (Fin.ext he)
    simp only [W,if_neg hn,if_neg hjk,mul_one,one_mul]
    exact prefixFee_le_high hd Q ε h p x w η α I ho (List.get_mem _ j)
  have hn (j : Fin T.length) : 0 ≤ W j * (if j = k then C₀ else 1) :=
    mul_nonneg (hW j) (ite_nonneg (stopChange_nn ..) zero_le_one)
  have hπ := prod_le_prod₀ (s := (univ : Finset (Fin T.length)))
    (fun j _ => hn j) (fun j _ => hm j)
  rw [prod_mul_distrib,prod_mul_distrib,prod_ite_eq' univ k (fun _ => C₀),
    prod_ite_eq' univ k (fun _ => V i₀),if_pos (mem_univ _),if_pos (mem_univ _)] at hπ
  rw [highPrefix,← List.ofFn_getElem_eq_map,Fin.prod_ofFn]
  exact hπ


end CritFPTAS.CA1V2J.P16.P16K3.ReqStop
end
