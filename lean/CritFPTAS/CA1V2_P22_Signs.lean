import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D13
import CritFPTAS.CA1V2_P10
import CritFPTAS.ahm2bN_rd5_identity
import CritFPTAS.AHRDv2N_fold_hyps
import CritFPTAS.RD12LN_hom_sum

/-!
# CA-1 v2, P22. Physical correction subsets

The inclusion-exclusion in AHPacket.lean:1028–1060 is over numerical
names. Here we first pass to the physical image. The length restriction
in D11.subsets is exact after retaining the cost coefficient (packets.md:108–121).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22
open Finset MeasureTheory AH AH.N CA2 ReadoutAsm SC.Phi
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ} (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
  (w : Word d x.t)

section Geometry

theorem atSite_vertex (hw : x.P.live w) (j : Fin (x.t+1)) :
    D11.atSite x w (D6.vertex x w j) = j.val := by
  have hinj := (SCB25.bare_path_props x.P w ((SC.KID.bare_path_simple x.P w).1 hw)).2.2.1
  unfold D11.atSite
  cases e : (List.range (x.t+1)).find? (fun i => D6.vertex x w i == D6.vertex x w j) with
  | none =>
    have h := List.find?_eq_none.mp e j.val (List.mem_range.mpr j.isLt)
    simp at h
  | some i =>
    have hi := List.mem_range.mp (List.mem_of_find?_eq_some e)
    have he := List.find?_some e
    exact hinj i j.val (by omega) (by omega) (eq_of_beq he)

theorem address_length (n : Name L p x) :
    D11.padLen x (D9.address L p x w n).val = (iv L p x n).len :=
  (D9.iv_data L p x n).2.1.symm

theorem address_pad (hw : x.P.live w) (n : Name L p x) :
    D11.pad x w (D9.address L p x w n).val = (iv L p x n).times := by
  unfold D11.pad
  rw [address_length]
  change Ico (D11.atSite x w (D6.vertex x w (procTime (iv L p x n))) - n.val.key.off)
    (D11.atSite x w (D6.vertex x w (procTime (iv L p x n))) - n.val.key.off +
      (iv L p x n).len) = _
  rw [atSite_vertex x w hw, D9.proc_eq, Nat.add_sub_cancel, ← (D9.iv_data L p x n).1]
  rfl

private lemma disjoint_times {H t : ℕ} (a b : SchedInterval t H)
    (hab : Disjoint (univ.filter fun j : Fin t => j.val ∈ a.times)
      (univ.filter fun j : Fin t => j.val ∈ b.times)) : Disjoint a.times b.times := by
  refine disjoint_left.mpr fun i hi hj => ?_
  let j : Fin t := ⟨i,lt_of_lt_of_le (mem_Ico.mp hi).2 a.property⟩
  exact disjoint_left.mp hab (show j ∈ _ from mem_filter.mpr ⟨mem_univ _,hi⟩)
    (mem_filter.mpr ⟨mem_univ _,hj⟩)

def chosen (F : Finset (Name L p x)) : D11.Signs L p x :=
  F.image (D9.address L p x w)

variable (F : Finset (Name L p x))

theorem address_inj (hw : x.P.live w) (hs : sep (kit Q L p x).tpl F) :
    Set.InjOn (D9.address L p x w) ↑F := by
  intro i hi j hj he
  by_contra h
  have hdis := disjoint_times (iv L p x i) (iv L p x j) (hs hi hj h)
  rw [← address_pad L p x w hw i, he, address_pad L p x w hw] at hdis
  have ht := rd5_mean_procTime_mem (iv L p x j)
  exact disjoint_left.mp hdis ht ht

theorem chosen_disjoint (hw : x.P.live w) (hs : sep (kit Q L p x).tpl F) :
    (chosen L p x w F : Set (D7.SignAddr L p x)).Pairwise
      fun a b => Disjoint (D11.pad x w a.val) (D11.pad x w b.val) := by
  intro a ha b hb h
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
  rw [address_pad L p x w hw, address_pad L p x w hw]
  exact disjoint_times _ _ (hs hi hj (fun he => h (congrArg _ he)))

theorem chosen_cost (hw : x.P.live w) (hs : sep (kit Q L p x).tpl F) :
    D11.signCost L p x (chosen L p x w F) = ∑ n ∈ F, (iv L p x n).len := by
  rw [D11.signCost, chosen, sum_image (address_inj Q L p x w F hw hs)]
  exact sum_congr rfl fun n _ => address_length L p x w n

variable (c : List (Part d x.t))

theorem address_banned (hw : x.P.live w) (i : Name L p x) :
    D9.address L p x w i ∈ D11.signs L p x w c ↔ ban L p x w c i := by
  classical
  rw [D11.signs, mem_filter, D9.corrections_eq, mem_image]
  refine ⟨?_,fun hi => ⟨mem_univ _,i,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩⟩
  rintro ⟨_,j,hj,he⟩
  exact (P10.ban_congr L p x w hw c j i he).mp (mem_filter.mp hj).2

private theorem no_ban (hw : x.P.live w) :
    chosen L p x w F ∩ D11.signs L p x w c = ∅ ↔ ∀ i ∈ F, ¬ ban L p x w c i := by
  rw [← disjoint_iff_inter_eq_empty, disjoint_left]
  constructor
  · intro h i hi hb
    exact h (mem_image_of_mem _ hi) ((address_banned L p x w c hw i).mpr hb)
  · intro h a ha hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact h i hi ((address_banned L p x w c hw i).mp hb)

/-- Discard corrections exceeding the *remaining* degree budget. -/
def affordable (c : List (Part d x.t)) : Finset (D11.Signs L p x) :=
  (D11.subsets L p x w c).filter fun T => D8.zGrade c + D11.signCost L p x T ≤ H p x

private theorem surviving (hw : x.P.live w) (hs : sep (kit Q L p x).tpl F)
    (hl : D8.zGrade c + (∑ n ∈ F, (iv L p x n).len) ≤ H p x) :
    ((affordable L p x w c).filter fun T => T ⊆ chosen L p x w F) =
      (chosen L p x w F ∩ D11.signs L p x w c).powerset := by
  classical
  ext T
  simp only [affordable,D11.subsets,mem_filter,mem_powerset,subset_inter_iff]
  refine ⟨fun e => ⟨e.2,e.1.1.1⟩, ?_⟩
  rintro ⟨ht,hb⟩
  rw [← chosen_cost Q L p x w F hw hs] at hl
  have ht' : D11.signCost L p x T ≤ D11.signCost L p x (chosen L p x w F) :=
    sum_le_sum_of_subset ht
  exact ⟨⟨⟨hb,by omega,(chosen_disjoint Q L p x w F hw hs).mono
    (coe_subset.mpr ht)⟩,by omega⟩,ht⟩

end Geometry

def positive (D : D11.Signs L p x) (s : D7.Signs L p x) : ℂ :=
  ∏ a ∈ D, (1 + unitRoot 2 (s a))

def negative (T : D11.Signs L p x) (s : D7.Signs L p x) : ℂ :=
  ∏ a ∈ T, -(starRingEnd ℂ) (unitRoot 2 (s a))

def exclusion (c : List (Part d x.t)) (s : D7.Signs L p x) : ℂ :=
  ∑ T ∈ affordable L p x w c, negative L p x T s

open Classical in
/-- The R15 average after both of D11's subset tests (packets.md:114). -/
theorem r15 (hw : x.P.live w) (c : List (Part d x.t)) (F : Finset (Name L p x))
    (hs : sep (kit Q L p x).tpl F) (hl : D8.zGrade c + (∑ n ∈ F, (iv L p x n).len) ≤ H p x) :
    (∫ s, positive L p x (chosen L p x w F) s * exclusion L p x w c s ∂D7.signLaw L p x) =
      if ∀ n ∈ F, ¬ ban L p x w c n then 1 else 0 := by
  have := D7.uniform_prob (by decide : 0 < 2)
  have : IsProbabilityMeasure (D7.signLaw L p x) := by unfold D7.signLaw; infer_instance
  simp only [exclusion, mul_sum]
  rw [integral_finsetSum _ (fun _ _ => Integrable.of_finite)]
  simp only [positive, negative, D7.sign_moment, ← sum_filter]
  rw [surviving Q L p x w F c hw hs hl]
  simp only [← no_ban L p x w F c hw]
  have he := sum_powerset_neg_one_pow_card (x := chosen L p x w F ∩ D11.signs L p x w c)
  have he' := congrArg (fun z : ℤ => (z : ℂ)) he
  by_cases e : chosen L p x w F ∩ D11.signs L p x w c = ∅ <;> simpa [e] using he'

section Tail

variable (ρ : Fin x.t → Fin m) (η : Ω L p x)

private lemma weight_lb (n : Name L p x) :
    rd5i_LB 0 (iv L p x n).len ((kit Q L p x).weight w ρ η n) := by
  intro ν hν
  unfold Engine.weight at hν
  have ht : ν ∈ (coef Q L p x w ρ η n).support := AH.N2.fold_support_C_mul _ _ hν
  unfold coef at ht
  obtain ⟨j, _, hj⟩ := mem_biUnion.mp (MvPolynomial.support_sum ht)
  have hm := AH.N2.fold_support_C_mul _ _ hj
  rw [RD12L.N.d7Mono_eq] at hm
  obtain rfl := mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
  simpa [rd5i_ω] using (D9.grades L p x n j).2.1

/-- The cost coordinate of the entire implicit product pays for the
physical correction. The other factors can have arbitrary degrees. -/
theorem long_product (F : Finset (Name L p x))
    (hl : H p x < ∑ n ∈ F, (iv L p x n).len) :
    (∏ i ∈ F, (kit Q L p x).weight w ρ η i) ∈ rd5i_I (H p x) := by
  apply rd5i_mem_I.mpr
  intro ν hν
  have h := rd5i_LB_prod (C := 0) F (fun n => (kit Q L p x).weight w ρ η n)
    (fun n => ((iv L p x n).len : ℤ)) (fun i _ => weight_lb Q L p x w ρ η i) ν hν
  rw [← Nat.cast_sum] at h
  simp only [rd5i_ω, Nat.cast_zero, zero_add, one_mul] at h
  omega

theorem long_ret (F : Finset (Name L p x))
    (hl : H p x < ∑ n ∈ F, (iv L p x n).len) (P : RPol) (a : A3) {k : ℕ} (hk : k ≤ H p x)
    (b : ℕ) :
    coefRet a k b (P * ∏ i ∈ F, (kit Q L p x).weight w ρ η i) = 0 :=
  rd5i_coefRet_of_mem_I ((rd5i_I _).mul_mem_left P (long_product Q L p x w ρ η F hl)) a hk b

theorem parts_grade (c : List (Part d x.t)) :
    ∀ ν ∈ (c.map (jet Q L p x w ρ η)).prod.support, ν 3 = D8.zGrade c := by
  classical
  induction c with
  | nil => simp [D8.zGrade]
  | cons i c ih =>
    intro ν hν
    rw [List.map_cons,List.prod_cons] at hν
    obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hν)
    have hz : u 3 = i.cost := by
      simp only [jet] at hu
      split at hu
      · obtain ⟨j,_,hj⟩ := mem_biUnion.mp (MvPolynomial.support_sum hu)
        have hm := AH.N2.fold_support_C_mul _ _ hj
        rw [RD12L.N.d7Mono_eq] at hm
        obtain rfl := mem_singleton.mp (MvPolynomial.support_monomial_subset hm)
        simp
      · simp at hu
    exact congrArg₂ (· + ·) hz (ih v hv)

/-- The simultaneous budget includes the recorded costs, even in
the presence of the auxiliary variable that is ultimately set to one. -/
theorem joint_tail (c : List (Part d x.t)) (F : Finset (Name L p x))
    (hl : H p x < D8.zGrade c + ∑ n ∈ F, (iv L p x n).len) :
    (c.map (jet Q L p x w ρ η)).prod * (∏ n ∈ F, (kit Q L p x).weight w ρ η n)
      ∈ rd5i_I (H p x) := by
  classical
  apply rd5i_mem_I.mpr
  intro ν hν
  obtain ⟨u,hu,v,hv,rfl⟩ := Finset.mem_add.mp (MvPolynomial.support_mul _ _ hν)
  have hz := parts_grade Q L p x w ρ η c u hu
  have h := rd5i_LB_prod (C := 0) F (fun n => (kit Q L p x).weight w ρ η n)
    (fun n => ((iv L p x n).len : ℤ)) (fun i _ => weight_lb Q L p x w ρ η i) v hv
  rw [← Nat.cast_sum] at h
  simp only [rd5i_ω,Nat.cast_zero,zero_add,one_mul] at h
  change H p x + 1 ≤ u 3 + v 3
  omega

end Tail

end CritFPTAS.CA1V2J.P22
end
