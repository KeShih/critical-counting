import CritFPTAS.CA1V2_P16K3_ArrowLabel
import CritFPTAS.CA1V2_P16K3_MatPorts
import CritFPTAS.CA1V2_P16K3_MatUSum
import CritFPTAS.CA1V2_P16K3_DemandSlot
import CritFPTAS.CA1V2_P16K3_ReqCodeMass

/-!
# Prefix mass of the actual time labels

A nonempty prefix determines its live pivot. At one pivot and slot,
the matrix count preserves the common prefix of the two arms. A scalar
label is determined by the arm and one incident tag once the alternative
and non-Z4 term are fixed. A forecast uses only its mass per pivot.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.TimeGeo
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K2Skeptic.DartCX
open ConcreteC (vEnc)
open Arrow MatJoint
open CritFPTAS.SCGen
open SCCutsPre.N.p5_aux (head?_of_prefix)
open scoped Classical
open private MatJoint.layer_overlap from CritFPTAS.CA1V2_P16K3_MatPorts
open private MatJoint.leg_card from CritFPTAS.CA1V2_P16K3_MatCount
open private DemandSum.tags DemandSum.tags_card DemandSum.atSlot_shape
  from CritFPTAS.CA1V2_P16K3_DemandSlot
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d : ℕ} (hd : 2 ≤ d) {x : Instc d} {w : Word d x.t} {L : Plan d}
local notation "Λ₀" => { i // i ∈ labelMenu L x w }
local notation "K₀" => (32 * (d:ℝ) * ((d:ℝ)+1)^3)

private theorem arm_bound (d : ℕ) : (d:ℝ) * armPrice d ≤ 32 * (d:ℝ) * ((d:ℝ)+1)^3 := by
  unfold armPrice
  have h : 0 ≤ (d:ℝ) := Nat.cast_nonneg _
  have h2 : 0 ≤ (d:ℝ)^2 := sq_nonneg _
  have h3 : 0 ≤ (d:ℝ)^3 := by positivity
  have h4 : 0 ≤ (d:ℝ)^4 := by positivity
  linarith only [h,h2,h3,h4]

private theorem prefix_pivot (hw : (x.P.bareRun w).isSome) {j k : Fin x.t} {Q : List x.V}
    (hj : Q.head? = some (bareVtx x.P w j.val)) (hk : Q.head? = some (bareVtx x.P w k.val)) :
    j = k := by
  obtain ⟨hbb,_⟩ := ConcreteD.N.bb_backbone_proof x.P w hw
  have hv : SCB25.bareVtx x.P w = ConcreteD.bbOf x.P w := D6.vertex_eq x w hw
  rw [hv] at hj hk
  exact Fin.ext (hbb.2 _ _ j.isLt.le k.isLt.le (Option.some.inj (hj.symm.trans hk)))

private theorem restrict_pos {α : Type} (S : Finset α) (μ : α → ℝ) (hμ : ∀ i, 0 ≤ μ i) :
    ∑ i ∈ S, μ i = ∑ i ∈ S.filter (fun i => 0 < μ i), μ i := by
  refine (sum_subset (filter_subset _ _) ?_).symm
  intro i hi hn
  exact le_antisymm (not_lt.mp (fun h => hn (mem_filter.mpr ⟨hi,h⟩))) (hμ i)

private theorem slot_ext (hw : (x.P.bareRun w).isSome) (b : Bool) (μ : Λ₀ → ℝ) (A : Λ₀ → List x.V)
    (m : ℕ) (P : ℕ → Fin d → D4.Inc d → Prop)
    (hμ : ∀ i, 0 ≤ μ i)
    (hs : ∀ i, 0 < μ i → P i.val.1.val i.val.2.1 i.val.2.2 ∧
      A i <+: arm x b i.val.2.2 ∧ μ i ≤ nominal d m)
    (hstart : ∀ j s q, P j s q → (arm x b q).head? = some (bareVtx x.P w j))
    (hslot : ∀ (j : Fin x.t) (s : Fin d) (Q : List x.V) (p : ℕ), Q.length = p+1 →
      ∀ S : Finset (D4.Inc d), (∀ q ∈ S, P j.val s q) → (∀ q ∈ S, Q <+: arm x b q) →
        ∑ _q ∈ S, nominal d m ≤ armPrice d * nominal d p) :
    SC.Hrel.HExt d K₀ A μ := by
  intro Q p hQ
  let U := univ.filter fun i => Q <+: A i
  let V := U.filter fun i => 0 < μ i
  rw [restrict_pos U μ hμ]
  change ∑ i ∈ V, μ i ≤ _
  by_cases hv : V.Nonempty
  · obtain ⟨u,hu⟩ := hv
    have hn : Q ≠ [] := by intro he; simp [he] at hQ
    have hp (i) (hi : i ∈ V) : Q <+: arm x b i.val.2.2 :=
      (mem_filter.mp (mem_filter.mp hi).1).2.trans (hs i (mem_filter.mp hi).2).2.1
    have hh (i) (hi : i ∈ V) : Q.head? = some (bareVtx x.P w i.val.1.val) :=
      (head?_of_prefix (hp i hi) hn).trans (hstart _ _ _ (hs i (mem_filter.mp hi).2).1)
    have hj (i) (hi : i ∈ V) : i.val.1 = u.val.1 :=
      prefix_pivot hw (hh i hi) (hh u hu)
    refine (sum_le_sum (s := V) (fun i hi => (hs i (mem_filter.mp hi).2).2.2)).trans ?_
    rw [← sum_fiberwise V (fun i => i.val.2.1) (fun _ => nominal d m)]
    refine le_trans (b := ∑ _s : Fin d, armPrice d * nominal d p) ?_ ?_
    · refine sum_le_sum fun s _ => ?_
      let W := V.filter fun i => i.val.2.1 = s
      let f := fun i : Λ₀ => i.val.2.2
      have hi : Set.InjOn f ↑W := by
        intro i h i' h' he
        obtain ⟨hi,hs⟩ := mem_filter.mp h
        obtain ⟨hi',hs'⟩ := mem_filter.mp h'
        exact Subtype.ext (Prod.ext ((hj i hi).trans (hj i' hi').symm)
          (Prod.ext (hs.trans hs'.symm) he))
      refine le_trans (b := ∑ _q ∈ W.image f, nominal d m) (by rw [sum_image hi]) ?_
      apply hslot u.val.1 s Q p hQ
      · intro q hq
        obtain ⟨i,h,rfl⟩ := mem_image.mp hq
        obtain ⟨hi,he⟩ := mem_filter.mp h
        have h' := (hs i (mem_filter.mp hi).2).1
        rw [hj i hi,he] at h'
        exact h'
      · intro q hq
        obtain ⟨i,h,rfl⟩ := mem_image.mp hq
        exact hp i (mem_filter.mp h).1
    · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (arm_bound d) (nominal_nn ..)
  · rw [not_nonempty_iff_eq_empty.mp hv,sum_empty]
    positivity

include hd in
theorem matrix_ext (hw : (x.P.bareRun w).isSome) (b : Bool) (μ : Λ₀ → ℝ) (A : Λ₀ → List x.V)
    (alt : Option (ℕ × Bool)) (term : CTerm) (R T a : ℕ) (hμ : ∀ i, 0 ≤ μ i)
    (h : ∀ i, 0 < μ i → let q := i.val.2.2
      q.1.ch = .mat ∧ q.1.alt = alt ∧ q.1.term = term ∧ q.1.term ≠ .z4 ∧
      (D4.mainLeg q.1).length - 1 = R ∧ (D4.testLeg q.1).length - 1 = T ∧
      common q.1 = a ∧ A i <+: arm x b q ∧ μ i ≤ nominal d (R+T-a)) :
    SC.Hrel.HExt d K₀ A μ := by
  refine slot_ext hw b μ A (R+T-a)
    (fun j s q => Layer x w L j j none s alt term 0 R T a q) hμ ?_
    (fun _ _ _ hp => arm_start b hp) ?_
  · intro i hi
    obtain ⟨hm,hl,ht,hz,hr,hT,ha,hp,hb⟩ := h i hi
    have hq := (mem_labelMenu i.val).mp i.property
    obtain ⟨h1,h2,h3,h4⟩ := MatJoint.layer_overlap hq hm
    rw [ha] at h1 h2 h3 h4
    exact ⟨⟨hq,hm,hl,ht,(atSlot_U hq hm hz).1,by omega,by omega,h1,by omega,by omega,h4⟩,hp,hb⟩
  · intro j s Q p hQ S hs hp
    exact slot_prefix hd hw j.isLt.le hs b Q hQ hp

include hd in
theorem fore_ext (hw : (x.P.bareRun w).isSome) (μ : Λ₀ → ℝ) (A : Λ₀ → List x.V)
    (hμ : ∀ i, 0 ≤ μ i)
    (h : ∀ i, 0 < μ i → A i = [bareVtx x.P w i.val.1.val])
    (hm : ∀ j : Fin x.t, ∑ i ∈ univ.filter (fun i => i.val.1 = j), μ i ≤ 1) :
    SC.Hrel.HExt d K₀ A μ := by
  intro Q p hQ
  let U := univ.filter fun i => Q <+: A i
  let V := U.filter fun i => 0 < μ i
  rw [restrict_pos U μ hμ]
  change ∑ i ∈ V, μ i ≤ _
  by_cases hv : V.Nonempty
  · obtain ⟨u,hu⟩ := hv
    have hn : Q ≠ [] := by intro he; simp [he] at hQ
    have hp (i) (hi : i ∈ V) : Q <+: [bareVtx x.P w i.val.1.val] :=
      h i (mem_filter.mp hi).2 ▸ (mem_filter.mp (mem_filter.mp hi).1).2
    have hh (i) (hi : i ∈ V) : Q.head? = some (bareVtx x.P w i.val.1.val) :=
      head?_of_prefix (hp i hi) hn
    have hsub : V ⊆ univ.filter (fun i : Λ₀ => i.val.1 = u.val.1) :=
      fun i hi => mem_filter.mpr ⟨mem_univ _,prefix_pivot hw (hh i hi) (hh u hu)⟩
    have hl := (hp u hu).length_le
    simp only [List.length_singleton,hQ] at hl
    rw [show p = 0 by omega,pow_zero,mul_one]
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hμ i)).trans ((hm u.val.1).trans ?_)
    have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hd') (one_le_pow₀ (by linarith))
  · rw [not_nonempty_iff_eq_empty.mp hv,sum_empty]
    positivity

private def ScalarLayer (x : Instc d) (w : Word d x.t) (L : Plan d)
    (j : ℕ) (s : Fin d) (alt : Option (ℕ × Bool)) (term : CTerm) (R : ℕ) (q : D4.Inc d) : Prop :=
  q ∈ D4.atSlot L x w j j none s ∧ D4.demand q.1 ∧ q.1.alt = alt ∧
    q.1.term = term ∧ q.1.term ≠ .z4 ∧ (D4.mainLeg q.1).length - 1 = R

variable {j : ℕ} {s : Fin d} {alt : Option (ℕ × Bool)} {term : CTerm} {R : ℕ}
    {q : D4.Inc d}

private theorem scalar_info (hq : ScalarLayer x w L j s alt term R q) :
    IsLeg x w j s (D4.mainLeg q.1) ∧ (D4.mainLeg q.1).length = R+1 ∧
    (arm x true q).head? = some (bareVtx x.P w j) ∧
    ∃ k ∈ DemandSum.tags x (arm x true q), D4.tagOf x q.1 = some k ∧
      q.1.legs = [(arm x true q).map vEnc] := by
  obtain ⟨hslot,hde,_,_,_,hlen⟩ := hq
  obtain ⟨A,ha,k,hk,ht,hA⟩ := DemandSum.atSlot_shape L x w hslot hde
  have hm : D4.mainLeg q.1 = A.map vEnc := by rw [D4.mainLeg,hA]; rfl
  have hd : arm x true q = A := by
    change MatJoint.decode x (D4.mainLeg q.1) = A
    simp [hm,MatJoint.decode,List.map_map,Function.comp_def,ConcreteC.vDec_vEnc]
  obtain ⟨y,_,rest,he⟩ := P7K.S1.Geo.arms_shape x w ha
  rw [hd,hm]
  refine ⟨⟨false,A,ha,rfl⟩,?_,by rw [he]; rfl,k,hk,ht,hA⟩
  rw [hm] at hlen
  simp only [he,List.length_map,List.length_cons] at hlen ⊢
  omega

private theorem scalar_code {u : D4.Inc d} (hq : ScalarLayer x w L j s alt term R q)
    (hu : ScalarLayer x w L j s alt term R u) : ReqRead.slotCode q = ReqRead.slotCode u := by
  have hn : term ≠ .z4 := by rw [← hq.2.2.2.1]; exact hq.2.2.2.2.1
  unfold ReqRead.slotCode ReqRead.demandKind ReqRead.depth
  rw [hq.2.2.1,hu.2.2.1,hq.2.2.2.1,hu.2.2.2.1]
  cases term <;> first | rfl | contradiction

private theorem scalar_fiber (S : Finset (D4.Inc d))
    (hs : ∀ q ∈ S, ScalarLayer x w L j s alt term R q)
    (B : List ℕ) (hb : ∀ q ∈ S, D4.mainLeg q.1 = B) :
    S.card ≤ 2 * (d+1) + 1 := by
  by_cases hne : S.Nonempty
  · obtain ⟨u,hu⟩ := hne
    let F := fun k => ReqRead.slotDecode x L j j none s (MatJoint.decode x B) k (ReqRead.slotCode u)
    have hsub : S ⊆ (DemandSum.tags x (MatJoint.decode x B)).image F := by
      intro q hq
      have ha : arm x true q = MatJoint.decode x B := congrArg (MatJoint.decode x) (hb q hq)
      obtain ⟨k,hk,ht,hA⟩ := (scalar_info (hs q hq)).2.2.2
      rw [ha] at hk hA
      refine mem_image.mpr ⟨k,hk,?_⟩
      unfold F
      rw [← scalar_code (hs q hq) (hs u hu)]
      exact (ReqRead.slotDecode_eq (hs q hq).1 ht hA).symm
    exact (card_le_card hsub).trans (card_image_le.trans (DemandSum.tags_card x _))
  · rw [not_nonempty_iff_eq_empty.mp hne,card_empty]
    exact Nat.zero_le _

include hd in
private theorem scalar_slot (hw : (x.P.bareRun w).isSome) (hj : j ≤ x.t)
    (Q : List x.V) (p : ℕ) (hQ : Q.length = p+1) (S : Finset (D4.Inc d))
    (hs : ∀ q ∈ S, ScalarLayer x w L j s alt term R q)
    (hp : ∀ q ∈ S, Q <+: arm x true q) :
    ∑ _q ∈ S, nominal d R ≤ armPrice d * nominal d p := by
  by_cases hne : S.Nonempty
  · obtain ⟨u,hu⟩ := hne
    have hpR : p ≤ R := by
      have h := (hp u hu).length_le
      change Q.length ≤ (MatJoint.decode x (D4.mainLeg u.1)).length at h
      rwa [hQ,MatJoint.decode,List.length_map,(scalar_info (hs u hu)).2.1,Nat.succ_le_succ_iff] at h
    let f := fun q : D4.Inc d => D4.mainLeg q.1
    have hlen (B) (hb : B ∈ S.image f) : IsLeg x w j s B ∧ B.length = R+1 := by
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
      exact ⟨(scalar_info (hs q hq)).1,(scalar_info (hs q hq)).2.1⟩
    have hleg : (S.image f).card ≤ 2*d^(R-p) := by
      by_cases hp0 : p = 0
      · subst p
        exact (MatJoint.leg_card hd hw hj s R _ hlen).trans
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega)))
      refine leg_ext hd x w hw hj s (Q.map vEnc) (by rw [List.length_map,hQ]; omega) _ _ ?_
      intro B hb
      obtain ⟨hl,hb'⟩ := hlen B hb
      refine ⟨hl,by rw [hb',List.length_map,hQ]; omega,?_⟩
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hb
      have ht := (hp q hq).map vEnc
      change Q.map vEnc <+: (MatJoint.decode x (f q)).map vEnc at ht
      rwa [(leg_props x w hw hj hl).2.2] at ht
    have hc : S.card ≤ 2*d^(R-p) * (2*(d+1)+1) := by
      refine (by_fiber S f _ ?_).trans (Nat.mul_le_mul_right _ hleg)
      intro B _
      exact scalar_fiber _ (fun q hq => hs q (mem_filter.mp hq).1) B (fun _ h => (mem_filter.mp h).2)
    have hd0 : (d:ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    rw [sum_const,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hc) (nominal_nn d _)).trans ?_
    push_cast
    have hB : 2 * (2*((d:ℝ)+1)+1) ≤ armPrice d := by
      unfold armPrice
      linarith only [Nat.cast_nonneg (α:=ℝ) d,sq_nonneg (d:ℝ)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hB (nominal_nn d p))
    unfold nominal
    rw [show ((d : ℝ)⁻¹) ^ R = ((d : ℝ)⁻¹) ^ (R-p) * ((d : ℝ)⁻¹) ^ p by
      rw [← pow_add,Nat.sub_add_cancel hpR]]
    apply le_of_eq
    calc
      _ = (2 * (2*((d:ℝ)+1)+1)) * (((d:ℝ) * (d:ℝ)⁻¹) ^ (R-p)) * ((d:ℝ)⁻¹) ^ p := by
        rw [mul_pow]; ring
      _ = _ := by rw [mul_inv_cancel₀ hd0,one_pow,mul_one]
  · rw [not_nonempty_iff_eq_empty.mp hne,sum_empty]
    exact mul_nonneg (armPrice_nonneg _) (nominal_nn ..)

include hd in
theorem scalar_ext (hw : (x.P.bareRun w).isSome) (μ : Λ₀ → ℝ) (A : Λ₀ → List x.V)
    (alt : Option (ℕ × Bool)) (term : CTerm) (R : ℕ) (hμ : ∀ i, 0 ≤ μ i)
    (h : ∀ i, 0 < μ i → let q := i.val.2.2
      D4.demand q.1 ∧ q.1.alt = alt ∧ q.1.term = term ∧ q.1.term ≠ .z4 ∧
      (D4.mainLeg q.1).length - 1 = R ∧ A i <+: arm x true q ∧ μ i ≤ nominal d R) :
    SC.Hrel.HExt d K₀ A μ := by
  refine slot_ext hw true μ A R
    (fun j s q => ScalarLayer x w L j s alt term R q) hμ ?_
    (fun _ _ _ hp => (scalar_info hp).2.2.1) ?_
  · intro i hi
    obtain ⟨hm,hl,ht,hz,hr,hp,hb⟩ := h i hi
    exact ⟨⟨(mem_labelMenu i.val).mp i.property,hm,hl,ht,hz,hr⟩,hp,hb⟩
  · intro j s Q p hQ S hs hp
    exact scalar_slot hd hw j.isLt.le Q p hQ S hs hp

end CritFPTAS.CA1V2J.P16.P16K3.TimeGeo
end
