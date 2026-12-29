import CritFPTAS.CA1V2_P16K3_ArrowBackbone
import CritFPTAS.CA1V2_P16K3_LinkPaid
import CritFPTAS.CA1V2_P16K3_ArrowTimePrice

/-! Collapse the full menu of preceding stops in an optional record.
Only the ordered stop rows enter the code, so this applies to wired
terminals and to all-static prefixes as well. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open P16K P16K.P3acx P16K2Skeptic.DartCX P7K P21
open LinkForm (issue stopRow extra linkKappa linkPrice spans)
open AH.N.RD8S (slotL)
open CritFPTAS.SCGen
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
variable {d m t : ℕ}

section Geometry
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {c : List (Part d x.t)} {I : Part d x.t}
  {z : P12.Profile d} {j : Fin x.t}

theorem Context.front_stops (hc : Context L p x w c) (ho : isOpt L p x c) (hI : I ∈ c) :
    List.Forall₂ (LinkForm.Stop x w) (D4.rows I.recd).dropLast (spans I) := by
  obtain ⟨r,hr,q,hq,_⟩ := split_rows (hc.decorate (List.ne_nil_of_mem hI)) hI (ho I hI).1
  rw [hq,List.dropLast_concat]
  have hst : List.Forall₂ (fun q ij => q ∈ D4.stopped L x w ij) r (spans I) :=
    List.forall₂_map_right_iff.mp (mem_product_iff_forall₂'.mp hr)
  have hz : ∀ q ∈ r, q.1.term ≠ .z4 :=
    fun y hy => (ho I hI).2.2.2 y (hq.symm ▸ List.mem_append_left _ hy)
  clear * - hst hz
  generalize spans I = ls at hst ⊢
  induction hst with
  | nil => exact .nil
  | cons hm _ ih =>
    exact .cons (LinkForm.stop_of_mem hm (hz _ List.mem_cons_self))
      (ih fun _ hu => hz _ (List.mem_cons_of_mem _ hu))

theorem Context.front_order (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hc : Context L p x w c) (ho : isOpt L p x c) (hI : I ∈ c) (hs : EmptySource L p x I) :
    (I.recd.base.strPiv ++ [I.recd.base.tmark]).Pairwise (· < ·) := by
  obtain ⟨B,idx,hidx⟩ := hs
  obtain ⟨v,ht,hcd,-,-,hp⟩ := hc.profile_data ho hI
  rw [hidx,S3w.restrict_terminal] at ht
  rw [hp,hidx]
  exact (empty_single_cd_pivots hd L p x hr hg idx.property.1 idx.property.2 ht hcd).2.2.2.1

def frontTags (z : P12.Profile d) (I : Part d t) (i : Fin z.1) :=
  (((D4.rows I.recd).dropLast.map fun q => q.1.term)[i.val]?).getD CTerm.static

private theorem front_gaps (hz : P12.FitsProfile I z) :
    (spans I).map (fun ij => ij.2 - ij.1) = List.ofFn z.2.2.2.1 := by
  have hzip : ∀ (xs : List ℕ) (m : ℕ),
      (xs.zip (xs.tail ++ [m])).map (fun ij => ij.2 - ij.1) = P12.gaps m xs := by
    intro xs m
    induction xs with
    | nil => rfl
    | cons a xs ih =>
      cases xs with
      | nil => simp [P12.gaps]
      | cons b xs =>
        simp only [List.tail_cons, List.cons_append, List.zip_cons_cons, List.map_cons, P12.gaps]
        exact congrArg (List.cons (b - a)) ih
  exact (hzip _ _).trans hz.2.symm

private theorem front_geometry (hstop : List.Forall₂ (LinkForm.Stop x w)
      (D4.rows I.recd).dropLast (spans I))
    (hfit : P12.FitsProfile I z)
    (hpw : (I.recd.base.strPiv ++ [I.recd.base.tmark]).Pairwise (· < ·))
    (htm : I.recd.base.tmark = j.val) :
    (D4.rows I.recd).dropLast = List.ofFn (fun i => stopRow x w (issue z j i) (frontTags z I i)) ∧
    ∀ i : Fin z.1, (1 ≤ z.2.2.2.1 i ∧ z.2.2.2.1 i ≤ x.t + 1) ∧
      D5.stopGap I.recd.base (issue z j i).val = z.2.2.2.1 i ∧
      frontTags z I i ∈ insert CTerm.static (extra x w z j i) := by
  let front := (D4.rows I.recd).dropLast
  have hlen : front.length = z.1 := by
    have he := congrArg List.length (front_gaps hfit)
    rwa [List.length_map,List.length_ofFn,← hstop.length_eq] at he
  have hl : front.length = I.recd.base.strPiv.length := by
    rw [show front.length = (spans I).length from hstop.length_eq, spans,List.length_zip]
    cases I.recd.base.strPiv <;> simp
  have issue_recover (xs : List ℕ) (j n : ℕ) (hp : (xs ++ [j]).Pairwise (· < ·))
      (hn : n < xs.length) : j - ((P12.gaps j xs).drop n).sum = xs[n] := by
    induction xs generalizing n with
    | nil => simp at hn
    | cons a xs ih =>
      cases n with
      | zero =>
        have hj : a < j := (List.pairwise_cons.mp hp).1 j (by simp)
        rw [List.drop_zero, (P12.gaps_spec j _ hp).2.2]
        simp only [List.head?_cons, Option.getD_some, List.getElem_cons_zero]
        omega
      | succ n =>
        exact ih n (List.pairwise_cons.mp hp).2 (Nat.lt_of_succ_lt_succ hn)
  have key (i : Fin z.1) :
      front[i.val]'(by rw [hlen]; exact i.isLt) = stopRow x w (issue z j i) (frontTags z I i) ∧
      (1 ≤ z.2.2.2.1 i ∧ z.2.2.2.1 i ≤ x.t + 1) ∧
      D5.stopGap I.recd.base (issue z j i).val = z.2.2.2.1 i ∧
      frontTags z I i ∈ insert CTerm.static (extra x w z j i) := by
    have hi : i.val < front.length := by rw [hlen]; exact i.isLt
    have hip : i.val < I.recd.base.strPiv.length := hl ▸ hi
    have his : i.val < (spans I).length := hstop.length_eq ▸ hi
    have hk : (issue z j i).val = I.recd.base.strPiv[i.val] := by
      change j.val - ((List.ofFn z.2.2.2.1).drop i.val).sum = _
      rw [hfit.2, ← htm]
      exact issue_recover _ _ _ hpw hip
    let ij := (spans I)[i.val]
    have hst : LinkForm.Stop x w front[i.val] ij := hstop.get hi his
    have hij : ij ∈ spans I := List.getElem_mem his
    have hki : ij.1 = (issue z j i).val := by
      refine Eq.trans ?_ hk.symm
      exact congrArg Prod.fst (List.getElem_zip (l := I.recd.base.strPiv)
        (l' := I.recd.base.strPiv.tail ++ [I.recd.base.tmark]) (i := i.val) (h := his))
    have hgj : ij.2 - ij.1 = z.2.2.2.1 i := by
      have hg := congrArg (fun l => l[i.val]?) (front_gaps hfit)
      simp only [List.getElem?_ofFn, dif_pos i.isLt, List.getElem?_map,
        List.getElem?_eq_getElem his, Option.map_some, Option.some.injEq] at hg
      exact hg
    obtain ⟨hgap, hlt, hle⟩ := stopGap_of_pairwise (a := ij.1) (b := ij.2) hpw hij
    have hkg : (issue z j i).val + z.2.2.2.1 i = ij.2 := by omega
    have hcde : frontTags z I i = (front[i.val]).1.term := by
      unfold frontTags
      rw [List.getElem?_map,List.getElem?_eq_getElem hi]; rfl
    rw [hcde]
    obtain ⟨hpos, hrow, htag⟩ := hst
    have hfin : (⟨ij.1, hpos⟩ : Fin x.t) = issue z j i := Fin.ext hki
    rw [hfin, hki] at hrow
    rw [hfin, hgj, hki] at htag
    refine ⟨hrow, ⟨by omega,by have := j.isLt; omega⟩, by rw [← hki,hgap,hgj], mem_insert.mpr ?_⟩
    rcases htag with hs | ⟨r, hr, he⟩
    · exact Or.inl hs
    exact Or.inr (mem_image.mpr ⟨r, mem_range.mpr hr, he.symm⟩)
  refine ⟨?_,fun i => (key i).2⟩
  refine List.ext_getElem (by rw [List.length_ofFn]; exact hlen) fun i hi hi' => ?_
  rw [List.getElem_ofFn]
  exact (key ⟨i, hlen ▸ hi⟩).1

end Geometry

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x)
  (M : Fin (x.t + 1) → ℝ)
local notation "L₀" => (plan hd Q ε h)
local notation "s₀" => (D0.small hd ε)
local notation "ν₀" => (D0.tube hd ε h)
variable (α : ℝ)

def frontBound : ℝ :=
  max 1 (((d:ℝ) - 1) * |D0.proj5 hd ε| +
    ((d:ℝ) - 1) * Real.exp 1 * D0.Link.prefactor hd ε h / α)

local notation "B₀" => (frontBound hd ε h α)
local notation "θ₀" => (Stop.price hd ε)
local notation "K₀" => (Stop.prefactor hd ε h (shifted_mark hd) (shifted_slope hd))
local notation "M₀" => (Stop.marker hd Q ε h p x (shifted_mark hd) (shifted_slope hd) w η α)

private def frontFee (J : IRec2 d) (z : P12.Profile d) (j : Fin x.t) (i : Fin z.1) (b : CTerm) :=
  Real.exp (ν₀ * (linkKappa b : ℝ)) *
    rowMajor hd Q ε h p x w η M (J,stopRow x w (issue z j i) b)

private theorem frontFee_nn (hm : ∀ i, 0 < M i)
    (J : IRec2 d) (z : P12.Profile d) (j : Fin x.t) (i : Fin z.1) (b : CTerm) :
    0 ≤ frontFee hd Q ε h p x w η M J z j i b :=
  mul_nonneg (Real.exp_pos _).le (mul_nonneg (norm_nonneg _) (rebate_nonneg x M hm _))

private theorem front_major_eq (J : IRec2 d) (z : P12.Profile d) (j : Fin x.t) (I : Part d x.t)
    (hcode : (D4.rows I.recd).dropLast =
      List.ofFn (fun i => stopRow x w (issue z j i) (frontTags z I i)))
    (hspec : ∀ i : Fin z.1, D5.stopGap I.recd.base (issue z j i).val = z.2.2.2.1 i ∧
      frontTags z I i ∈ insert CTerm.static (extra x w z j i))
    (hgap : ∀ i : Fin z.1, D5.stopGap J.base (issue z j i).val = z.2.2.2.1 i) :
    frontMajor hd Q ε h p x w η M I.recd =
      ∏ i, frontFee hd Q ε h p x w η M J z j i (frontTags z I i) := by
  rw [frontMajor,hcode,List.map_ofFn,List.prod_ofFn]
  refine prod_congr rfl fun i _ => ?_
  have hc : frontTags z I i = .static ∨ ∃ r, frontTags z I i = .u4E (z.2.2.2.1 i) r := by
    rcases mem_insert.mp (hspec i).2 with hc | hc
    · exact Or.inl hc
    · unfold extra at hc
      obtain ⟨r, _, hr⟩ := mem_image.mp hc
      exact Or.inr ⟨r, hr.symm⟩
  have hne : frontTags z I i ≠ .z4 := by rcases hc with hc | ⟨_, hc⟩ <;> rw [hc] <;> simp
  have hκ : (stopRow x w (issue z j i) (frontTags z I i)).1.kappa =
      linkKappa (frontTags z I i) := by
    rcases hc with hc | ⟨_, hc⟩ <;> rw [hc] <;> simp [linkKappa, stopRow, D4.annotate, D4.vacant, RowD.kappa]
  simp only [frontFee,Function.comp_apply,rowMajor,hκ,
    LinkForm.unitFixedRow_stop_congr hd L₀ p x w η I.recd J _ _ hne
      ((hspec i).1.trans (hgap i).symm)]
  rfl

private theorem issuing_stop (J : IRec2 d) (k : Fin x.t) (b : CTerm) :
    issuing x (J,stopRow x w k b) = k.castSucc := by
  have he : D6.index x J (stopRow x w k b) = some (.inr (k.castSucc,slotL (letterAt w k))) := by
    simp [D6.index,D6.atFin,stopRow,D4.annotate,D4.vacant,Nat.lt_succ_of_lt k.isLt]
    rfl
  rw [issuing]
  dsimp only
  rw [he]
  rfl

private theorem front_menu (hα : 0 < α) (hw : (x.P.bareRun w).isSome) (hs : SampleGood hd Q ε h p x η)
    (hM : ∀ t, M₀ t ≤ M t)
    (J : IRec2 d) (z : P12.Profile d) (j : Fin x.t) (i : Fin z.1)
    (hgap : D5.stopGap J.base (issue z j i).val = z.2.2.2.1 i)
    (hg : 1 ≤ z.2.2.2.1 i) (hgt : z.2.2.2.1 i ≤ x.t + 1) :
    ∑ b ∈ insert CTerm.static (extra x w z j i), frontFee hd Q ε h p x w η M J z j i b ≤
      B₀ * θ₀ ^ (z.2.2.2.1 i) := by
  let k := issue z j i
  let e := fun b => (J,stopRow x w k b)
  let v := fun b => Real.exp (ν₀ * (linkKappa b : ℝ))
  let F := frontFee hd Q ε h p x w η M J z j i
  have hm : 0 < M k.castSucc := (Stop.marker_pos hd Q ε h p x (shifted_mark hd)
    (shifted_slope hd) w η α hα _).trans_le (hM _)
  have hst : F .static ≤ ((d:ℝ) - 1) * |D0.proj5 hd ε| * θ₀ ^ (z.2.2.2.1 i) := by
    have hnm : ¬ marked (J,stopRow x w (issue z j i) .static) := by
      simp [marked,stopRow,D4.annotate,D4.vacant]
    unfold F frontFee rowMajor rebate
    rw [if_neg hnm,mul_one]
    exact LinkForm.link_static_le hd Q ε h p x w η J z j i hgap
  have he : ∑ b ∈ extra x w z j i, F b ≤
      ((d:ℝ) - 1) * Real.exp ν₀ * K₀ / α * θ₀ ^ (z.2.2.2.1 i) := by
    refine rowMajor_sum hd Q ε h p x w η M (extra x w z j i) e v k.castSucc
      (fun b _ => issuing_stop x w J k b) hm ?_ _ ?_
    · intro b hb
      unfold extra at hb
      obtain ⟨r,_,rfl⟩ := mem_image.mp hb
      exact Or.inr (Or.inl ⟨_,_,rfl⟩)
    · refine (LinkForm.link_extra_le hd Q ε h p x (shifted_mark hd) (shifted_slope hd)
        w η α J z j i hα hw hs hgap hg hgt).trans (mul_le_mul_of_nonneg_right (hM _) ?_)
      have hK := Stop.prefactor_nn hd ε h (shifted_mark hd) (shifted_slope hd)
      have hθ := Stop.price_pos hd ε
      have hd' := sub_nonneg.mpr (show (1 : ℝ) ≤ d by exact_mod_cast (by omega : 1 ≤ d))
      positivity
  rw [sum_insert (by simp [extra])]
  refine (add_le_add hst he).trans ?_
  rw [← add_mul]
  have hK := Stop.prefactor_nn hd ε h (shifted_mark hd) (shifted_slope hd)
  have hd' := sub_nonneg.mpr (show (1 : ℝ) ≤ d by exact_mod_cast (by omega : 1 ≤ d))
  have ht : ν₀ ≤ 1 := (LinkSum.tube_bounds hd ε h).1.trans (by norm_num)
  refine mul_le_mul_of_nonneg_right (le_trans ?_ (le_max_right _ _))
    (pow_nonneg (Stop.price_pos hd ε).le _)
  exact add_le_add le_rfl (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ht) hd') hK) hα.le)

theorem frontMajor_sum (hα : 0 < α) (hr : 1 ≤ p.R) (hw : (x.P.bareRun w).isSome)
    (hs : SampleGood hd Q ε h p x η) (hM : ∀ i, M₀ i ≤ M i)
    (j : Fin x.t) {k l G : ℕ} {z : P12.Profile d} (hz : z ∈ P12.profiles hd ε h k l G)
    {X : Type*} (S : Finset X) (f : X → Part d x.t)
    (hS : ∀ y ∈ S, ∃ c, Context L₀ p x w c ∧ isOpt L₀ p x c ∧ f y ∈ c ∧
      EmptySource L₀ p x (f y) ∧ P12.FitsProfile (f y) z ∧ (f y).recd.base.tmark = j.val)
    (hi : Set.InjOn (fun y => (D4.rows (f y).recd).dropLast) (S : Set X)) :
    (∑ y ∈ S, frontMajor hd Q ε h p x w η M (f y).recd) ≤
      B₀ ^ k * Real.exp (-4 * s₀ * (G : ℝ)) := by
  have hm : ∀ i, 0 < M i := fun i => (Stop.marker_pos hd Q ε h p x (shifted_mark hd)
    (shifted_slope hd) w η α hα i).trans_le (hM i)
  have hb : 1 ≤ B₀ := le_max_left _ _
  obtain hS0|⟨y₀,hy₀⟩ := S.eq_empty_or_nonempty
  · rw [hS0,sum_empty]
    exact mul_nonneg (pow_nonneg (zero_le_one.trans hb) _) (Real.exp_pos _).le
  let menu (i : Fin z.1) := insert CTerm.static (extra x w z j i)
  let tags (y : X) := frontTags z (f y)
  have data (y : X) (hy : y ∈ S) :
      (D4.rows (f y).recd).dropLast = List.ofFn (fun i => stopRow x w (issue z j i) (tags y i)) ∧
      ∀ i : Fin z.1, (1 ≤ z.2.2.2.1 i ∧ z.2.2.2.1 i ≤ x.t + 1) ∧
        D5.stopGap (f y).recd.base (issue z j i).val = z.2.2.2.1 i ∧ tags y i ∈ menu i := by
    obtain ⟨c,hc,ho,hI,hsrc,hfit,htm⟩ := hS y hy
    exact front_geometry (hc.front_stops ho hI) hfit
      (hc.front_order hd hr (two_le_plan_g hd Q ε h) ho hI hsrc) htm
  have hinj : Set.InjOn tags (S : Set X) := by
    intro y hy z' hz' he
    refine hi hy hz' ?_
    dsimp only
    rw [(data y hy).1,(data z' hz').1,he]
  let J := (f y₀).recd
  let V := frontFee hd Q ε h p x w η M J z j
  have hv := frontFee_nn hd Q ε h p x w η M hm J z j
  have hd₀ := (data y₀ hy₀).2
  have hs₀ (i : Fin z.1) :
      ∑ b ∈ menu i, V i b ≤ B₀ * θ₀ ^ (z.2.2.2.1 i) :=
    front_menu hd Q ε h p x w η M α hα hw hs hM J z j i (hd₀ i).2.1 (hd₀ i).1.1 (hd₀ i).1.2
  refine le_trans ?_ ((prod_le_prod₀ (s := (univ : Finset (Fin z.1))) (fun i _ => sum_nonneg fun b _ => hv i b)
    (fun i _ => hs₀ i)).trans ?_)
  · rw [prod_univ_sum menu V]
    let out (t : Fin z.1 → CTerm) := ∏ i, V i (t i)
    refine le_trans (b := ∑ y ∈ S, out (tags y)) (sum_le_sum fun y hy => ?_) ?_
    · exact (front_major_eq hd Q ε h p x w η M J z j (f y) (data y hy).1
        (fun i => ((data y hy).2 i).2) (fun i => (hd₀ i).2.1)).le
    · rw [← sum_image hinj]
      apply sum_le_sum_of_subset_of_nonneg
      · intro t ht
        obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
        exact Fintype.mem_piFinset.mpr fun i => ((data y hy).2 i).2.2
      · exact fun t _ _ => prod_nonneg fun i _ => hv i _
  · simp only [P12.profiles,mem_sigma,mem_range] at hz
    obtain ⟨hk,_,_,_,hdesc⟩ := hz
    have hg : ∑ i, z.2.2.2.1 i = G := by
      split at hdesc
      · rename_i he
        exact he.2.2
      · exact (notMem_empty _ hdesc).elim
    rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,prod_pow_eq_pow_sum,hg,
      Stop.price_eq hd ε h,Stop.tilt,← Real.exp_nat_mul]
    have he : (G:ℝ) * -(4 * s₀) = -4 * s₀ * G := by ring
    rw [he]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hb hk.le) (Real.exp_pos _).le

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
end
