import CritFPTAS.CA1V2_P16K3_MatUSum
import CritFPTAS.CA1V2_P22K_A2_1_cx_Frames
import CritFPTAS.CA1V2_P16K3_DemandSlot
import CritFPTAS.CA1V2_P16K3_ReqCodeMass
import CritFPTAS.CA1V2_P16K3_ReqRoleRows
import CritFPTAS.CA1V2_P16K3_MatPorts
import CritFPTAS.CA1V2_P7K_S2w_Frame
import CritFPTAS.CA1V2_P16K3_TimeGeo

/-! Prefix mass of required rows with fixed alternative, name scheme and radius.
The name is evaluated at the declaration time determined by the live pivot.
The prefix may lie on either arm. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K2Skeptic.DartCX
open MatJoint P7K
open CritFPTAS.SCGen
open SCCutsPre.N.p5_aux (head?_of_prefix)
open scoped Classical
open private MatJoint.layer_overlap from CritFPTAS.CA1V2_P16K3_MatPorts
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d : ℕ} (hd : 2 ≤ d) {x : Instc d} {w : Word d x.t} {L : Plan d}
  {Λ : Type} [Fintype Λ]

private def eraseDesc (q : D4.Inc d) : D4.Inc d :=
  (q.1,{q.2 with nm := q.2.nm.map fun n => {n with desc := []}})

theorem core_clip_mem {wd j : ℕ} {name : Option (TieName d)}
    {s : Fin d} {u q : D4.Inc d}
    (hu : u ∈ D4.atSlot L x w wd j name s) (he : S3w.Same u q) :
    core (clip q) ∈ D4.atSlot L x w wd j (name.map fun n => {n with desc := []}) s := by
  have he' : core q = u :=
    (show core q = core u from Prod.ext he.1 he.2).trans (S2w.atSlot_facts hu).1.bare
  change eraseDesc (core q) ∈ _
  rw [he']
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hu
  cases name <;> exact List.mem_map.mpr ⟨r,hr,rfl⟩

theorem core_clip_slot {wd j : ℕ} {name : Option (TieName d)}
    {s : Fin d} {u q : D4.Inc d}
    (hu : u ∈ D4.atSlot L x w wd j name s) (he : S3w.Same u q) :
    core (clip q) ∈ D4.atSlot L x w (clip q).2.wd j (clip q).2.nm s := by
  have hn : u.2.nm = name := by obtain ⟨r,_,rfl⟩ := List.mem_map.mp hu; rfl
  change _ ∈ D4.atSlot L x w q.2.wd j (q.2.nm.map fun n => {n with desc := []}) _
  rw [he.wd,he.nm,hn,(S2w.atSlot_facts hu).2.1]
  exact core_clip_mem hu he

local notation "K₀" => (32 * (d:ℝ) * ((d:ℝ)+1)^3)

private theorem arm_bound (d : ℕ) : (d:ℝ) * armPrice d ≤ 32 * (d:ℝ) * ((d:ℝ)+1)^3 := by
  unfold armPrice
  have h : 0 ≤ (d:ℝ) := Nat.cast_nonneg _
  have h2 : 0 ≤ (d:ℝ)^2 := sq_nonneg _
  have h3 : 0 ≤ (d:ℝ)^3 := by positivity
  have h4 : 0 ≤ (d:ℝ)^4 := by positivity
  linarith only [h,h2,h3,h4]

private theorem restrict_pos {α : Type} (S : Finset α) (μ : α → ℝ) (hμ : ∀ i, 0 ≤ μ i) :
    ∑ i ∈ S, μ i = ∑ i ∈ S.filter (fun i => 0 < μ i), μ i := by
  refine (sum_subset (filter_subset _ _) ?_).symm
  intro i hi hn
  exact le_antisymm (not_lt.mp (fun h => hn (mem_filter.mpr ⟨hi,h⟩))) (hμ i)

include hd in
theorem slot_ext (hw : (x.P.bareRun w).isSome) (b : Bool) (μ : Λ → ℝ) (q : Λ → D4.Inc d)
    (m : ℕ) (P : ℕ → Fin d → D4.Inc d → Prop) (hμ : ∀ i, 0 ≤ μ i)
    (hinj : Set.InjOn (fun i => core (q i)) {i | 0 < μ i})
    (hs : ∀ i, 0 < μ i → (q i).1.pos ≤ x.t ∧
      (∃ s, P (q i).1.pos s (core (q i))) ∧ μ i ≤ nominal d m)
    (hstart : ∀ j s z, P j s z → (arm x b z).head? = some (bareVtx x.P w j))
    (hslot : ∀ (j : ℕ), j ≤ x.t → ∀ (s : Fin d) (Q : List x.V) (p : ℕ), Q.length = p+1 →
      ∀ S : Finset (D4.Inc d), (∀ z ∈ S, P j s z) → (∀ z ∈ S, Q <+: arm x b z) →
        ∑ _z ∈ S, nominal d m ≤ armPrice d * nominal d p) :
    SC.Hrel.HExt d K₀ (fun i => arm x b (q i)) μ := by
  intro Q p hQ
  let U := univ.filter fun i => Q <+: arm x b (q i)
  let V := U.filter fun i => 0 < μ i
  rw [restrict_pos U μ hμ]
  change ∑ i ∈ V, μ i ≤ _
  by_cases hv : V.Nonempty
  · obtain ⟨u,hu⟩ := hv
    let slot : Λ → Fin d := fun i =>
      if hi : 0 < μ i then Classical.choose (hs i hi).2.1 else ⟨0,by omega⟩
    have hP (i) (hi : i ∈ V) : P (q i).1.pos (slot i) (core (q i)) := by
      have hpos := (mem_filter.mp hi).2
      simp only [slot, dif_pos hpos]
      exact Classical.choose_spec (hs i hpos).2.1
    have hn : Q ≠ [] := by intro he; simp [he] at hQ
    have hp (i) (hi : i ∈ V) : Q <+: arm x b (core (q i)) :=
      (mem_filter.mp (mem_filter.mp hi).1).2
    have hh (i) (hi : i ∈ V) : Q.head? = some (bareVtx x.P w (q i).1.pos) :=
      (head?_of_prefix (hp i hi) hn).trans (hstart _ _ _ (hP i hi))
    obtain ⟨hbb,_⟩ := ConcreteD.N.bb_backbone_proof x.P w hw
    have hvtx : SCB25.bareVtx x.P w = ConcreteD.bbOf x.P w := D6.vertex_eq x w hw
    rw [hvtx] at hh
    have hu' := (hs u (mem_filter.mp hu).2).1
    have hj (i) (hi : i ∈ V) : (q i).1.pos = (q u).1.pos :=
      hbb.2 _ _ (hs i (mem_filter.mp hi).2).1 hu' (Option.some.inj ((hh i hi).symm.trans (hh u hu)))
    refine (sum_le_sum (s := V) (fun i hi => (hs i (mem_filter.mp hi).2).2.2)).trans ?_
    rw [← sum_fiberwise V slot (fun _ => nominal d m)]
    refine le_trans (b := ∑ _s : Fin d, armPrice d * nominal d p) ?_ ?_
    · refine sum_le_sum fun s _ => ?_
      let W := V.filter fun i => slot i = s
      let f := fun i => core (q i)
      have hi : Set.InjOn f ↑W := by
        intro i h i' h' he
        exact hinj (mem_filter.mp (mem_filter.mp h).1).2 (mem_filter.mp (mem_filter.mp h').1).2 he
      refine le_trans (b := ∑ _z ∈ W.image f, nominal d m) (by rw [sum_image hi]) ?_
      apply hslot (q u).1.pos hu' s Q p hQ
      · intro z hz
        obtain ⟨i,h,rfl⟩ := mem_image.mp hz
        obtain ⟨hi,he⟩ := mem_filter.mp h
        have h' := hP i hi
        rw [hj i hi,he] at h'
        exact h'
      · intro z hz
        obtain ⟨i,h,rfl⟩ := mem_image.mp hz
        exact hp i (mem_filter.mp h).1
    · rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (arm_bound d) (nominal_nn ..)
  · rw [not_nonempty_iff_eq_empty.mp hv,sum_empty]
    positivity

include hd in
theorem matrix_ext (hw : (x.P.bareRun w).isSome) (b : Bool) (μ : Λ → ℝ) (q : Λ → D4.Inc d)
    (offset : ℕ) (nm : ℕ → Option (TieName d)) (alt : Option (ℕ × Bool))
    (term : CTerm) (rho R T a : ℕ) (hμ : ∀ i, 0 ≤ μ i)
    (hinj : Set.InjOn (fun i => core (q i)) {i | 0 < μ i})
    (hs : ∀ i, 0 < μ i → (q i).1.pos ≤ x.t ∧
      ∃ s, core (q i) ∈ D4.atSlot L x w ((q i).1.pos - offset) (q i).1.pos
        (nm ((q i).1.pos - offset)) s)
    (h : ∀ i, 0 < μ i → (q i).1.ch = .mat ∧ (q i).1.alt = alt ∧
      (q i).1.term = term ∧ (q i).1.rho = rho ∧
      (D4.mainLeg (q i).1).length - 1 = R ∧ (D4.testLeg (q i).1).length - 1 = T ∧
      common (q i).1 = a ∧ μ i ≤ nominal d (R+T-a)) :
    SC.Hrel.HExt d K₀ (fun i => arm x b (q i)) μ := by
  refine slot_ext hd hw b μ q (R+T-a)
    (fun j s z => Layer x w L (j-offset) j (nm (j-offset)) s alt term rho R T a z) hμ hinj ?_
    (fun _ _ _ hp => arm_start b hp) ?_
  · intro i hi
    obtain ⟨hm,hl,ht,hρ,hr,hT,ha,hb⟩ := h i hi
    obtain ⟨hj,s,hq⟩ := hs i hi
    obtain ⟨h1,h2,h3,h4⟩ := MatJoint.layer_overlap hq (show (core (q i)).1.ch = .mat from hm)
    change common (core (q i)).1 = a at ha
    change (D4.mainLeg (core (q i)).1).length - 1 = R at hr
    change (D4.testLeg (core (q i)).1).length - 1 = T at hT
    rw [ha] at h1 h2 h3 h4
    exact ⟨hj,⟨s,hq,hm,hl,ht,hρ,by omega,by omega,h1,by omega,by omega,h4⟩,hb⟩
  · intro j hj s Q p hQ S hs hp
    exact slot_prefix hd hw hj hs b Q hQ hp

theorem core_role_slot {p : Par} {c : List (Part d x.t)}
    {I : Part d x.t} {u : Atom d x.t} {q : D4.Inc d}
    (hc : c ∈ D8.placements L p x w) (hi : I ∈ c)
    (hu : u ∈ atoms (altAgy.W2.canonPart L p I)) (hq : u.row = some q) :
    q.2.wd = u.mark ∧ ∃ s, core q ∈ D4.atSlot L x w q.2.wd q.1.pos q.2.nm s := by
  obtain ⟨q₀,hq₀,rfl⟩ := row_of_atom hu hq
  have hdec := ((of_decide_eq_true (List.mem_filter.mp hc).2).resolve_left
    (List.ne_nil_of_mem hi)).1
  obtain ⟨hn,hw⟩ := back_fields hdec hi hq₀
  obtain ⟨wd,nm,s,z,hz,he⟩ := P22.K.A2.CX.row_shape hc hi
    (List.mem_of_mem_drop hq₀ : q₀ ∈ D4.rows I.recd) hn
  exact ⟨hw.trans (mark_eq hu).symm,s,core_clip_slot hz he⟩

theorem pivot_mass {K : ℝ} {r : ℕ} {p : Λ → Fin x.t} {μ : Λ → ℝ} {A : Λ → List x.V}
    (hA : TimeGeo.Arms x w K r p μ A) (j : Fin x.t) :
    ∑ i ∈ univ.filter (fun i => p i = j), μ i ≤ K := by
  let z := (P16K.P2cx.backbone x w).v j.val
  have h := hA.ext [z] 0 rfl
  rw [pow_zero,mul_one] at h
  rw [restrict_pos _ μ hA.nn]
  refine le_trans ?_ h
  apply sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => hA.nn i)
  intro i hi
  obtain ⟨hi,hμ⟩ := mem_filter.mp hi
  have ha := (hA.valid i hμ).1.1
  rw [(mem_filter.mp hi).2] at ha
  obtain ⟨t,ht⟩ := List.head?_eq_some_iff.mp ha
  exact mem_filter.mpr ⟨mem_univ _,t,ht.symm⟩

private theorem prefix_pivot (hw : (x.P.bareRun w).isSome) {j k : Fin x.t} {Q : List x.V}
    (hj : Q.head? = some (bareVtx x.P w j.val)) (hk : Q.head? = some (bareVtx x.P w k.val)) :
    j = k := by
  obtain ⟨hbb,_⟩ := ConcreteD.N.bb_backbone_proof x.P w hw
  have hv : SCB25.bareVtx x.P w = ConcreteD.bbOf x.P w := D6.vertex_eq x w hw
  rw [hv] at hj hk
  exact Fin.ext (hbb.2 _ _ j.isLt.le k.isLt.le (Option.some.inj (hj.symm.trans hk)))

include hd in
theorem fore_ext (hw : (x.P.bareRun w).isSome) (pos : Λ → Fin x.t) (μ : Λ → ℝ) (A : Λ → List x.V)
    (hμ : ∀ i, 0 ≤ μ i)
    (h : ∀ i, 0 < μ i → A i = [bareVtx x.P w (pos i).val])
    (hm : ∀ j : Fin x.t, ∑ i ∈ univ.filter (fun i => pos i = j), μ i ≤ 1) :
    SC.Hrel.HExt d K₀ A μ := by
  intro Q p hQ
  let U := univ.filter fun i => Q <+: A i
  let V := U.filter fun i => 0 < μ i
  rw [restrict_pos U μ hμ]
  change ∑ i ∈ V, μ i ≤ _
  by_cases hv : V.Nonempty
  · obtain ⟨u,hu⟩ := hv
    have hn : Q ≠ [] := by intro he; simp [he] at hQ
    have hp (i) (hi : i ∈ V) : Q <+: [bareVtx x.P w (pos i).val] :=
      h i (mem_filter.mp hi).2 ▸ (mem_filter.mp (mem_filter.mp hi).1).2
    have hh (i) (hi : i ∈ V) : Q.head? = some (bareVtx x.P w (pos i).val) :=
      head?_of_prefix (hp i hi) hn
    have hsub : V ⊆ univ.filter (fun i : Λ => pos i = pos u) :=
      fun i hi => mem_filter.mpr ⟨mem_univ _,prefix_pivot hw (hh i hi) (hh u hu)⟩
    have hl := (hp u hu).length_le
    simp only [List.length_singleton,hQ] at hl
    rw [show p = 0 by omega,pow_zero,mul_one]
    refine (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hμ i)).trans ((hm (pos u)).trans ?_)
    have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d by omega)
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) hd') (one_le_pow₀ (by linarith))
  · rw [not_nonempty_iff_eq_empty.mp hv,sum_empty]
    positivity

open ConcreteC (vEnc)
open private MatJoint.leg_card from CritFPTAS.CA1V2_P16K3_MatCount
open private DemandSum.tags DemandSum.tags_card DemandSum.atSlot_shape
  from CritFPTAS.CA1V2_P16K3_DemandSlot
private def ScalarLayer (x : Instc d) (w : Word d x.t) (L : Plan d)
    (wd j : ℕ) (name : Option (TieName d)) (s : Fin d) (code : ReqRead.DemandCode)
    (R : ℕ) (q : D4.Inc d) : Prop :=
  q ∈ D4.atSlot L x w wd j name s ∧ D4.demand q.1 ∧ ReqRead.slotCode q = code ∧
    (D4.mainLeg q.1).length - 1 = R

variable {wd j : ℕ} {name : Option (TieName d)} {s : Fin d} {code : ReqRead.DemandCode}
    {R : ℕ} {q : D4.Inc d}

private theorem scalar_info (hq : ScalarLayer x w L wd j name s code R q) :
    IsLeg x w j s (D4.mainLeg q.1) ∧ (D4.mainLeg q.1).length = R+1 ∧
    (arm x true q).head? = some (bareVtx x.P w j) ∧
    ∃ k ∈ DemandSum.tags x (arm x true q), D4.tagOf x q.1 = some k ∧
      q.1.legs = [(arm x true q).map vEnc] := by
  obtain ⟨hslot,hde,_,hlen⟩ := hq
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

private theorem scalar_fiber (S : Finset (D4.Inc d))
    (hs : ∀ q ∈ S, ScalarLayer x w L wd j name s code R q)
    (B : List ℕ) (hb : ∀ q ∈ S, D4.mainLeg q.1 = B) :
    S.card ≤ 2 * (d+1) + 1 := by
  by_cases hne : S.Nonempty
  · obtain ⟨u,hu⟩ := hne
    let F := fun k => ReqRead.slotDecode x L wd j name s (MatJoint.decode x B) k code
    have hsub : S ⊆ (DemandSum.tags x (MatJoint.decode x B)).image F := by
      intro q hq
      have ha : arm x true q = MatJoint.decode x B := congrArg (MatJoint.decode x) (hb q hq)
      obtain ⟨k,hk,ht,hA⟩ := (scalar_info (hs q hq)).2.2.2
      rw [ha] at hk hA
      refine mem_image.mpr ⟨k,hk,?_⟩
      unfold F
      rw [← (hs q hq).2.2.1]
      exact (ReqRead.slotDecode_eq (hs q hq).1 ht hA).symm
    exact (card_le_card hsub).trans (card_image_le.trans (DemandSum.tags_card x _))
  · rw [not_nonempty_iff_eq_empty.mp hne,card_empty]
    exact Nat.zero_le _

include hd in
private theorem scalar_slot (hw : (x.P.bareRun w).isSome) (hj : j ≤ x.t)
    (Q : List x.V) (p : ℕ) (hQ : Q.length = p+1) (S : Finset (D4.Inc d))
    (hs : ∀ q ∈ S, ScalarLayer x w L wd j name s code R q)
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
theorem scalar_ext (hw : (x.P.bareRun w).isSome) (μ : Λ → ℝ) (q : Λ → D4.Inc d)
    (offset : ℕ) (nm : ℕ → Option (TieName d)) (code : ReqRead.DemandCode)
    (R : ℕ) (hμ : ∀ i, 0 ≤ μ i)
    (hinj : Set.InjOn (fun i => core (q i)) {i | 0 < μ i})
    (hs : ∀ i, 0 < μ i → (q i).1.pos ≤ x.t ∧
      ∃ s, core (q i) ∈ D4.atSlot L x w ((q i).1.pos - offset) (q i).1.pos
        (nm ((q i).1.pos - offset)) s)
    (h : ∀ i, 0 < μ i → D4.demand (q i).1 ∧ ReqRead.slotCode (q i) = code ∧
      (D4.mainLeg (q i).1).length - 1 = R ∧ μ i ≤ nominal d R) :
    SC.Hrel.HExt d K₀ (fun i => arm x true (q i)) μ := by
  refine slot_ext hd hw true μ q R
    (fun j s z => ScalarLayer x w L (j-offset) j (nm (j-offset)) s code R z) hμ hinj ?_
    (fun _ _ _ hp => (scalar_info hp).2.2.1) ?_
  · intro i hi
    obtain ⟨hj,s,hq⟩ := hs i hi
    obtain ⟨hm,hc,hr,hb⟩ := h i hi
    exact ⟨hj,⟨s,hq,hm,hc,hr⟩,hb⟩
  · intro j hj s Q p hQ S hs hp
    exact scalar_slot hd hw hj Q p hQ S hs hp


def matrixTerm (c : ReqRead.DemandCode) : CTerm :=
  if c.1.2 = 0 then .static else if c.1.2 = 1 then .u2lo else
    if c.1.2 = 2 then .u2hi c.2.2 else .z4

def matrixRho (c : ReqRead.DemandCode) := if c.1.2 = 3 then c.2.2 else 0

private theorem matrix_code {u : D4.Inc d}
    (hu : u ∈ D4.atSlot L x w wd j name s) (hm : u.1.ch = .mat)
    (hc : ReqRead.slotCode u = code) :
    u.1.alt = ReqRead.altDecode code.1.1 code.2.1 ∧
    u.1.term = matrixTerm code ∧ u.1.rho = matrixRho code := by
  subst code
  constructor
  · change u.1.alt = ReqRead.altDecode (ReqRead.altSign u.1.alt) ((u.1.alt.map Prod.fst).getD 0)
    rcases u.1.alt with _ | ⟨n,b⟩
    · rfl
    cases b <;> rfl
  by_cases hz : u.1.term = .z4
  · simp only [matrixTerm,matrixRho,ReqRead.slotCode,ReqRead.depth,ReqRead.demandKind,hz] <;>
      exact ⟨rfl,rfl⟩
  obtain ⟨hρ,ht⟩ := MatJoint.atSlot_U hu hm hz
  rcases ht with ht|ht|⟨k,ht⟩ <;>
    simp only [matrixTerm,matrixRho,ReqRead.slotCode,ReqRead.depth,ReqRead.demandKind,ht,hρ] <;>
    exact ⟨rfl,rfl⟩

include hd in
theorem matrix_code_ext (hw : (x.P.bareRun w).isSome) (b : Bool) (μ : Λ → ℝ) (q : Λ → D4.Inc d)
    (offset : ℕ) (nm : ℕ → Option (TieName d)) (code : ReqRead.DemandCode)
    (R T a : ℕ) (hμ : ∀ i, 0 ≤ μ i)
    (hinj : Set.InjOn (fun i => core (q i)) {i | 0 < μ i})
    (hs : ∀ i, 0 < μ i → (q i).1.pos ≤ x.t ∧
      ∃ s, core (q i) ∈ D4.atSlot L x w ((q i).1.pos - offset) (q i).1.pos
        (nm ((q i).1.pos - offset)) s)
    (h : ∀ i, 0 < μ i → (q i).1.ch = .mat ∧ ReqRead.slotCode (q i) = code ∧
      (D4.mainLeg (q i).1).length - 1 = R ∧ (D4.testLeg (q i).1).length - 1 = T ∧
      common (q i).1 = a ∧ μ i ≤ nominal d (R+T-a)) :
    SC.Hrel.HExt d K₀ (fun i => arm x b (q i)) μ := by
  refine matrix_ext hd hw b μ q offset nm (ReqRead.altDecode code.1.1 code.2.1)
    (matrixTerm code) (matrixRho code) R T a hμ hinj hs ?_
  intro i hi
  obtain ⟨_,s,hq⟩ := hs i hi
  obtain ⟨hm,hc,hr⟩ := h i hi
  obtain ⟨ha,ht,hρ⟩ := matrix_code (code := code) hq hm hc
  exact ⟨hm,ha,ht,hρ,hr⟩

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole
end
