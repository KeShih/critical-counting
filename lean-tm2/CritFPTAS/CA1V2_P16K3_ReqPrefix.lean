import CritFPTAS.CA1V2_P16K3_ReqMatAtom
import CritFPTAS.CA1V2_P16K3_ReqStopFibre
import CritFPTAS.CA1V2_P16_alt_agy_OptPred
import CritFPTAS.CA1V2_P12_Stretch
import CritFPTAS.CA1V2_P16K3_ReqStopPaid

/-! A common stop prefix for directional, ordinary and permanent records.
The rate pays every term of the stop menu, including its one possible
change. Only the ordered list of actual stops must be injective. -/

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
local notation "C₀" => (stopChange hd ε h)
local notation "A₀" => (menuRate hd ε h α)

def prefixRate := max 1 (A₀ + C₀)
local notation "B₀" => (prefixRate hd ε h α)

theorem prefixRate_one : 1 ≤ B₀ := le_max_left _ _

def prefixFee (J : IRec2 d) (q : D4.Inc d) :=
  if q.1.term = .z4 then Real.exp (ν₀ * q.1.kappa) * ReqRead.edgeCap hd Q ε h p x w (J,q)
  else raised hd Q ε h p x w η H₀ (J,q)
local notation "V₀" => (prefixFee hd Q ε h p x w η α)

def prefixPrice (I : Part d x.t) := ((ReqLayout.front I).map (V₀ I.recd)).prod
local notation "P₀" => (prefixPrice hd Q ε h p x w η α)

theorem prefixFee_nn (J : IRec2 d) (q : D4.Inc d) : 0 ≤ V₀ J q :=
  ite_nonneg (mul_nonneg (Real.exp_pos _).le (ReqRead.edgeCap_nn ..)) (raised_nn ..)

theorem prefixPrice_nn (I : Part d x.t) : 0 ≤ P₀ I := by
  refine List.prod_nonneg fun v hv => ?_
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp hv
  exact prefixFee_nn ..

def prefixOK (I : Part d x.t) : Prop :=
  List.Forall₂ (fun ij q => q ∈ D4.stopped L₀ x w ij) (spans I) (ReqLayout.front I) ∧
    (I.recd.base.strPiv ++ [I.recd.base.tmark]).Pairwise (· < ·) ∧ I.recd.base.tmark ≤ x.t
local notation "O₀" => (prefixOK hd Q ε h x w)

theorem prefixOK_of_mem {I : Part d x.t} {c : List (Part d x.t)} {h' : List (Replay d x.t)}
    (hc : c ∈ D4.decorate L₀ p x w h') (hi : I ∈ c) (hs : ReqLayout.sorted x I.hist) :
    O₀ I := by
  obtain ⟨hf,hp,ht,_⟩ := ReqLayout.front_spec hc hi
  rw [prefixOK,spans,hp,ht]
  exact ⟨hf,List.pairwise_append.mpr ⟨hs.1,by simp,
    fun i hi j hj => (List.mem_singleton.mp hj).symm ▸ hs.2.1 i hi⟩,hs.2.2⟩

private def gapSpans (j : ℕ) (xs : List ℕ) := xs.zip (xs.tail ++ [j])

private def slotFee (J : IRec2 d) (ij : D4.Span) (t : CTerm) : ℝ :=
  if t = .z4 then C₀ * θ₀ ^ (ij.2 - ij.1) else
    if hj : ij.1 < x.t then tag hd Q ε h p x w η H₀ J ⟨ij.1,hj⟩ t else 0
local notation "F₀" => (slotFee hd Q ε h p x w η α)

private def slotTerms (ij : D4.Span) : Finset CTerm :=
  if hj : ij.1 < x.t then
    insert .z4 (menu (ij.2 - ij.1)
      (range (D4.depth x w ij.1 (slotL (letterAt w ⟨ij.1,hj⟩)))))
  else ∅

private theorem slotFee_nn (J : IRec2 d) (ij : D4.Span) (t : CTerm) : 0 ≤ F₀ J ij t := by
  unfold slotFee
  split
  · exact mul_nonneg (stopChange_nn ..) (pow_nonneg (Stop.price_pos ..).le _)
  split
  · exact tag_nn ..
  · exact le_rfl

private theorem slotFee_sum (hα : 0 < α) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η)
    {I : Part d x.t} (ho : O₀ I) {ij : D4.Span} (hi : ij ∈ spans I) :
    ∑ t ∈ slotTerms x w ij, F₀ I.recd ij t ≤ B₀ * θ₀ ^ (ij.2 - ij.1) := by
  obtain ⟨hg,hlt,hj⟩ := stopGap_of_pairwise (a := ij.1) (b := ij.2) ho.2.1 hi
  have ht : ij.1 < x.t := hlt.trans_le (hj.trans ho.2.2)
  let S := range (D4.depth x w ij.1 (slotL (letterAt w ⟨ij.1,ht⟩)))
  let M := menu (ij.2 - ij.1) S
  have he : slotTerms x w ij = insert .z4 M := dif_pos ht
  have hne : CTerm.z4 ∉ M := fun h => menu_ne_z4 _ h rfl
  rw [he,sum_insert hne]
  have hm : (∑ t ∈ M, F₀ I.recd ij t) ≤ A₀ * θ₀ ^ (ij.2 - ij.1) := by
    refine le_trans (le_of_eq (sum_congr rfl ?_))
      (tag_menu hd Q ε h p x w η α I.recd ⟨ij.1,ht⟩ (ij.2-ij.1) hα hw hs hg
        (by omega) (by have := ho.2.2; omega) S)
    intro t ht'
    simp only [slotFee,if_neg (menu_ne_z4 _ ht'),dif_pos ht]
  rw [show F₀ I.recd ij .z4 = C₀ * θ₀ ^ (ij.2-ij.1) from if_pos rfl]
  refine (add_le_add le_rfl hm).trans ?_
  rw [← add_mul,add_comm C₀]
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (Stop.price_pos ..).le _)

private theorem slotFee_le {I : Part d x.t} (ho : O₀ I) {J : IRec2 d}
    (hp : I.recd.base.strPiv = J.base.strPiv)
    (ht : I.recd.base.tmark = J.base.tmark)
    {ij : D4.Span} (hi : ij ∈ spans I) {q : D4.Inc d}
    (hq : q ∈ D4.stopped L₀ x w ij) :
    q.1.term ∈ slotTerms x w ij ∧ V₀ I.recd q ≤ F₀ J ij q.1.term := by
  obtain ⟨hg,hlt,hj⟩ := stopGap_of_pairwise (a := ij.1) (b := ij.2) ho.2.1 hi
  have hidx : ij.1 < x.t := hlt.trans_le (hj.trans ho.2.2)
  rw [slotTerms,dif_pos hidx]
  by_cases hz : q.1.term = .z4
  · refine ⟨mem_insert.mpr (Or.inl hz),?_⟩
    rw [prefixFee,if_pos hz,slotFee,if_pos hz]
    refine (stopChange_row hd Q ε h p x w I.recd hq hz).trans ?_
    rw [hg,Stop.price_eq hd ε h,Stop.tilt,← Real.exp_nat_mul]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
      have h₀ := mul_nonneg (D0.small_pos hd h).le
        (Nat.cast_nonneg (α := ℝ) (ij.2 - ij.1))
      linarith only [h₀])) (stopChange_nn ..)
  obtain ⟨hj,hrow,htag⟩ := LinkForm.stop_of_mem hq hz
  let j : Fin x.t := ⟨ij.1,hj⟩
  have hbl : q = stopRow x w j q.1.term := hrow
  have hmem : q.1.term ∈ menu (ij.2 - ij.1) (range (D4.depth x w ij.1 (slotL (letterAt w j)))) := by
    apply mem_insert.mpr
    rcases htag with hs | ⟨r,hr,he⟩
    · exact Or.inl hs
    · exact Or.inr (mem_image.mpr ⟨r,mem_range.mpr hr,he.symm⟩)
  refine ⟨mem_insert_of_mem hmem,?_⟩
  rw [prefixFee,if_neg hz,slotFee,if_neg hz,dif_pos hidx]
  have he : D5.stopGap I.recd.base j.val = D5.stopGap J.base j.val := by
    simp only [D5.stopGap,hp,ht]
  refine le_of_eq ((Eq.trans ?_ (raised_tag hd Q ε h p x w η H₀ I.recd j hmem)).trans
    (tag_congr hd Q ε h p x w η H₀ I.recd j J _ hz he))
  exact congrArg (fun v => raised hd Q ε h p x w η H₀ (I.recd,v)) hbl


private theorem span_price (j : ℕ) (xs : List ℕ) :
    (∏ i : Fin (gapSpans j xs).length, B₀ * θ₀ ^
      (((gapSpans j xs).get i).2 - ((gapSpans j xs).get i).1)) =
      B₀ ^ xs.length * Real.exp (-4 * s₀ * (P12.gaps j xs).sum) := by
  have span_gaps (xs : List ℕ) :
      (gapSpans j xs).map (fun ij => ij.2 - ij.1) = P12.gaps j xs := by
    unfold gapSpans
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      cases xs with
      | nil => simp [P12.gaps]
      | cons b xs =>
        simp only [List.tail_cons,List.cons_append,List.zip_cons_cons,List.map_cons,P12.gaps]
        exact congrArg (List.cons (b-a)) ih
  have hlen : (gapSpans j xs).length = xs.length := by
    simp only [gapSpans,List.length_zip,List.length_append,List.length_singleton,List.length_tail]
    omega
  have hsum : (∑ i : Fin (gapSpans j xs).length,
      (((gapSpans j xs).get i).2 - ((gapSpans j xs).get i).1)) = (P12.gaps j xs).sum := by
    have he := congrArg List.sum (span_gaps xs)
    rw [← List.ofFn_get (gapSpans j xs),List.map_ofFn,List.sum_ofFn] at he
    exact he
  rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_pow_eq_pow_sum,
    hsum,hlen,Stop.price_eq hd ε h,Stop.tilt,← Real.exp_nat_mul]
  congr 2
  ring

private theorem front_shape {I : Part d x.t} (ho : O₀ I) {j : ℕ} {xs : List ℕ}
    (ht : I.recd.base.tmark = j) (hp : I.recd.base.strPiv = xs) :
    List.Forall₂ (fun ij q => q ∈ D4.stopped L₀ x w ij) (gapSpans j xs) (ReqLayout.front I) := by
  rw [← ht,← hp]
  exact ho.1

variable {X : Type*}

theorem prefixSum (hα : 0 < α) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (S : Finset X) (f : X → Part d x.t)
    (hi : Set.InjOn (fun y => ReqLayout.front (f y)) (S : Set X)) (j : ℕ) (xs : List ℕ)
    (hS : ∀ y ∈ S, O₀ (f y) ∧ (f y).recd.base.tmark = j ∧ (f y).recd.base.strPiv = xs) :
    (∑ y ∈ S, P₀ (f y)) ≤ B₀ ^ xs.length * Real.exp (-4 * s₀ * (P12.gaps j xs).sum) := by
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
      code y i ∈ M i ∧ V₀ (f y).recd (pick y i) ≤ V i (code y i) := by
    have hi' : T.get i ∈ spans (f y) := by rw [← he y hy]; exact List.get_mem _ _
    exact slotFee_le hd Q ε h p x w η α (hS y hy).1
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
  · change ((r y).map (V₀ (f y).recd)).prod ≤ _
    rw [get y hy,List.map_ofFn,List.prod_ofFn]
    exact prod_le_prod₀ (fun i _ => prefixFee_nn ..) (fun i _ => (hp y hy i).2)
  · rw [← sum_image hcode]
    apply sum_le_sum_of_subset_of_nonneg
    · intro t ht
      obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
      exact Fintype.mem_piFinset.mpr fun i => (hp y hy i).1
    · exact fun t _ _ => prod_nonneg fun i _ => slotFee_nn ..

/-- Profile version. No condition on the outgoing terminal channel or
on the number of terminal roles is used. -/
theorem prefixProfile (hα : 0 < α) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (S : Finset X) (f : X → Part d x.t)
    (hi : Set.InjOn (fun y => ReqLayout.front (f y)) (S : Set X)) (j : ℕ)
    {k l G : ℕ} {z : P12.Profile d} (hz : z ∈ P12.profiles hd ε h k l G)
    (hS : ∀ y ∈ S, O₀ (f y) ∧ (f y).recd.base.tmark = j ∧ P12.FitsProfile (f y) z) :
    (∑ y ∈ S, P₀ (f y)) ≤ B₀ ^ k * Real.exp (-4 * s₀ * G) := by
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
  refine (prefixSum hd Q ε h p x w η α hα hw hs S f hi j (r u)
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

theorem prefixRate_le :
    prefixRate hd ε h (D0.Link.alpha hd ε h) ≤ max 1 (D0.Link.mass hd ε h + C₀) :=
  max_le_max le_rfl (add_le_add (menuRate_le hd ε h) le_rfl)

theorem prefixFee_eq (I : IRec2 d) (q : D4.Inc d) (hq : q.1.ch = .stop) :
    V₀ I q = Real.exp (ν₀ * q.1.kappa) *
      ReqRead.offPrice hd Q ε h p x w η H₀ (I,q) *
        (if q.1.term = .z4 then ReqRead.edgeCap hd Q ε h p x w (I,q) else 1) := by
  by_cases hz : q.1.term = .z4 <;>
    simp only [prefixFee,raised,ReqRead.offPrice,hq,hz,if_true,if_false,mul_one]

theorem prefixPrice_prod (I : Part d x.t) (ho : O₀ I) :
    P₀ I = ∏ i : Fin (ReqLayout.front I).length,
      let q := (ReqLayout.front I).get i
      Real.exp (ν₀ * q.1.kappa) *
        ReqRead.offPrice hd Q ε h p x w η H₀ (I.recd,q) *
          (if q.1.term = .z4 then ReqRead.edgeCap hd Q ε h p x w (I.recd,q) else 1) := by
  rw [prefixPrice,← List.ofFn_getElem_eq_map,Fin.prod_ofFn]
  refine prod_congr rfl fun i _ => ?_
  obtain ⟨ij,_,hq⟩ := P7K.S3w.forall₂_mem ho.1 (List.get_mem (ReqLayout.front I) i)
  obtain ⟨_,_,_,hc,_⟩ := P7K.S4c.stopped_data L₀ x w hq
  exact prefixFee_eq hd Q ε h p x w η α I.recd _ hc

/-- It is enough to bound the total coefficient in each fibre of
the ordered stop list. Different owners need not have the same price. -/
theorem prefixWeighted (hα : 0 < α) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (S : Finset X) (f : X → Part d x.t)
    (F : X → ℝ) (hF : ∀ y ∈ S, 0 ≤ F y)
    {K : ℝ} (hK : 0 ≤ K) (j : ℕ) (xs : List ℕ)
    (hS : ∀ y ∈ S, O₀ (f y) ∧ (f y).recd.base.tmark = j ∧ (f y).recd.base.strPiv = xs)
    (hf : ∀ l ∈ S.image (fun y => ReqLayout.front (f y)),
      (∑ y ∈ S.filter (fun y => ReqLayout.front (f y) = l), F y) ≤ K) :
    (∑ y ∈ S, F y * P₀ (f y)) ≤
      K * (B₀ ^ xs.length * Real.exp (-4 * s₀ * (P12.gaps j xs).sum)) := by
  let r := fun y => ReqLayout.front (f y)
  let T := S.image r
  let W := fun y => P₀ (f y)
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
  have hsum := prefixSum hd Q ε h p x w η α hα hw hs T (fun l => f (R l)) hi
    j xs (fun l _ => hS _ (hR l))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hsum hK)
  rw [← sum_fiberwise_of_maps_to (s := S) (t := T) (g := r)
    (fun i hi => mem_image_of_mem _ hi),mul_sum]
  refine sum_le_sum fun l hl => ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hf l hl) (prefixPrice_nn ..))
  rw [sum_mul]
  exact sum_le_sum fun y hy => mul_le_mul_of_nonneg_left
    ((hR' l hl).2 y hy) (hF y (mem_filter.mp hy).1)
end CritFPTAS.CA1V2J.P16.P16K3.ReqStop
end
