import CritFPTAS.CA1V2_P16K2_P3dartS_cx_Geometry
import CritFPTAS.CA1V2_P16_alt_agyR2_Demand
import CritFPTAS.CA1V2_P25_Supply
import CritFPTAS.SCShortN_z7_first
import CritFPTAS.SCB25N_pi_count_robs

/-!
Matrix endpoints of required rows. A pin may close a loop, so the
incoming port uses the parent of a remote pin instead of the repeated
vertex. The parent is an endpoint of the same dart and loses just one
edge of length. The change term needs a nonzero change coefficient.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqMatPorts
open Finset Function AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open Predict P16K P16K.P2cx P7K P7K.S1 P16K2Skeptic.DartCX P22.K.A2.CX ConcreteC
open ConcreteCA1.L (CmT)
open private P25.altAgy.RowsZ4Bounds.arms_leg_len_le
  P25.altAgy.RowsZ4Bounds.legEdges_card_le_legsEdgeCount
  from CritFPTAS.CA1V2_P25_alt_agy_RowsZ4Bounds
open private P25.Volume.slot_legs P25.Volume.LeanRow from CritFPTAS.CA1V2_P25_Supply
open private SCShort.length_le_mx_of_mem_leaves from CritFPTAS.SCShortN_z6_switch_diff
open private SCShort.mx_shortAt_le from CritFPTAS.SCShortN_z7_first
open private SCB25.bareVtx_inj from CritFPTAS.SCB25N_pi_count_robs
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
variable {d : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {q q₀ : D4.Inc d} {I : IRec2 d} {j wd : ℕ} {s : Fin d} {name : Option (TieName d)}

def leg (out : Bool) (r : RowD) := if out then D4.mainLeg r else D4.testLeg r

def port (x : Instc d) (out : Bool) (r : RowD) : D8.Dart x :=
  if out then D4.undart x (r.matIO.getD (0,0)).1 else D4.undart x (r.matIO.getD (0,0)).2

def eligible (x : Instc d) (w : Word d x.t) (out : Bool) (r : RowD) : Prop :=
  let m := (leg out r).length - 1
  ∃ k ∈ ({m,m-1} : Finset ℕ), ∃ A : List x.V,
    (⟨r.pos,A⟩ : Key x) ∈ inKeys x w k (port x out r) ∧
    A <+: (leg out r).map (vDec x.P)

private def path (x : Instc d) (w : Word d x.t) (j : ℕ) (Y : List ℕ) (e : D8.Dart x) : Prop :=
  ∃ A : List x.V, SC.Hrel.IsArm (P2cx.backbone x w) j A ∧
    A.map vEnc <+: Y ∧ Y.length ≤ A.length + 1 ∧
    A.getLast?.getD x.P.root ∈ ({e.1,e.2} : Finset x.V)

private theorem full_path (hw : x.P.live w) (hj : j ≤ x.t) {A : List x.V}
    (ha : A ∈ D4.arms x w j s false) {e : D8.Dart x}
    (he : e ∈ SC.Cover.incTags x.P.GS (A.getLast?.getD x.P.root)) :
    path x w j (A.map vEnc) e := by
  refine ⟨A,P2cx.isArm hw hj ha,List.prefix_refl _,by simp,?_⟩
  simp only [mem_insert,mem_singleton]
  exact (mem_filter.mp he).2.2.imp Eq.symm Eq.symm

private theorem remote_path (hw : x.P.live w) (hj : j ≤ x.t) {B : List x.V}
    (ha : B ∈ D4.arms x w j s true) {v a : x.V} {rest : List x.V}
    (he : B.reverse = v :: a :: rest) : path x w j (B.map vEnc) (v,a) := by
  obtain ⟨hy,hchain,hnd⟩ := leg_of_arm hw hj ha
  have hlen : 2 ≤ B.length := by
    have hz := congrArg List.length he
    rw [List.length_reverse,List.length_cons,List.length_cons] at hz
    omega
  have hn : B.dropLast.head? = some (D6.vertex x w j) := by
    rw [List.dropLast_eq_take,List.head?_take,if_neg (by omega),hy]
  refine ⟨B.dropLast,⟨hn,hnd,?_,?_⟩,?_,?_,?_⟩
  · rw [List.dropLast_eq_take]
    exact hchain.take _
  · intro hpos h
    have hb : 1 < B.dropLast.length := by
      by_contra! hle
      rw [List.getElem?_eq_none hle] at h
      contradiction
    have hp : B.dropLast <+: B := by rw [List.dropLast_eq_take]; exact List.take_prefix _ _
    have hm : B[1]? = some (D6.vertex x w (j-1)) := by
      obtain ⟨l,hl⟩ := hp
      rw [← hl,List.getElem?_append_left hb]
      exact h
    obtain ⟨y,l,hroot,hb'⟩ := D1.arms_start x w ha
    have hs := Geo.slotRoot_slots x w hroot
    rw [if_neg (by omega : j ≠ 0)] at hs
    rw [hb'] at hm
    exact (x.P.slot_adj _ _ _ _ hs).2 hm.symm
  · rw [List.dropLast_eq_take]
    exact (List.take_prefix _ _).map _
  · rw [List.length_map,List.length_dropLast]
    omega
  · rw [← List.reverse_reverse B,he,List.reverse_cons,List.dropLast_append_of_ne_nil (by simp),
      List.dropLast_singleton,List.append_nil,
      ← List.head?_reverse,List.reverse_reverse]
    exact mem_insert_of_mem (mem_singleton_self _)

private theorem outputs_path (hw : x.P.live w) (hj : j ≤ x.t) {r : RowD}
    (hr : r ∈ D4.outputs x w j s) (hm : r.ch = .mat) (out : Bool) :
    path x w j (leg out r) (port x out r) := by
  obtain ⟨A,hA,ha⟩ := List.mem_flatMap.mp hr
  rcases List.mem_cons.mp ha with rfl|ha
  · contradiction
  obtain ⟨o,ho,hu⟩ := List.mem_flatMap.mp ha
  rcases List.mem_cons.mp hu with rfl|hu
  · contradiction
  obtain ⟨⟨b,test⟩,hb,hr⟩ := List.mem_filterMap.mp hu
  dsimp only at hr
  split at hr
  · cases hr
  cases hr
  cases out with
  | true =>
    change path x w j (A.map vEnc) (D4.undart x (D4.dart o))
    rw [D1.undart_dart]
    exact full_path hw hj hA (mem_toList.mp ho)
  | false =>
    change path x w j ((A.map vEnc :: test)[1]?.getD (A.map vEnc)) (D4.undart x (D4.dart b))
    rw [D1.undart_dart]
    rcases List.mem_append.mp hb with hb|hb
    · obtain ⟨b',hb',he⟩ := List.mem_map.mp hb
      cases he
      exact full_path hw hj hA (mem_toList.mp hb')
    · obtain ⟨B,hB,he⟩ := List.mem_filterMap.mp hb
      split at he
      · rename_i v u rest hrev
        split at he
        · contradiction
        cases he
        exact remote_path hw hj hB hrev
      · contradiction

private theorem slot_path (hw : x.P.live w) (hj : q.1.pos ≤ x.t)
    (h₀ : q₀ ∈ D4.atSlot L x w wd q.1.pos name s) (hs : S3w.Same q₀ q)
    (hm : q.1.ch = .mat) (out : Bool) :
    path x w q.1.pos (leg out q.1) (port x out q.1) := by
  obtain ⟨ℓ,hℓ,t,ht,hq₀⟩ := mem_atSlot h₀
  obtain ⟨v,hv,hu⟩ := List.mem_flatMap.mp ht
  obtain ⟨a,rfl,_⟩ := mem_alternatives hv
  obtain ⟨_,hch,_,_,_,hmio,hlegs,_⟩ := er_fields (er_of_mem_terms hu)
  have hch' : ℓ.ch = .mat := by
    rw [hs.ch,hq₀] at hm
    exact hch.symm.trans hm
  rcases List.mem_cons.mp hℓ with rfl|hℓ
  · contradiction
  unfold leg port D4.testLeg D4.mainLeg
  rw [hs.matIO,hs.legs,hq₀]
  simp only [D4.annotate]
  rw [hmio,hlegs]
  exact outputs_path hw hj hℓ hch' out

private theorem path_key {r : RowD} {out : Bool} (hh : path x w r.pos (leg out r) (port x out r))
    (hj : r.pos ≤ x.t) (hcap : (((leg out r).length - 3 : ℕ) : ℕ∞) ≤
      Geo3.capHi x.P.GS (D6.vertex x w) CmT r.pos) : eligible x w out r := by
  obtain ⟨A,hA,hpref,hmiss,hend⟩ := hh
  have hhead : A.head? = some (D6.vertex x w r.pos) := hA.1
  have hlen := List.length_pos_iff.mpr (Walks.ne_nil_of_head hhead)
  have hl : A.length = A.length - 1 + 1 := by omega
  have hle := hpref.length_le
  rw [List.length_map] at hle
  refine ⟨A.length-1,?_,A,mem_biUnion.mpr ⟨A.getLast?.getD x.P.root,hend,mem_sigma.mpr ⟨?_,?_⟩⟩,?_⟩
  · simp only [mem_insert,mem_singleton]
    omega
  · refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hj),?_⟩
    exact (ENat.natCast_le_natCast.mpr
      (by omega : A.length - 1 - 2 ≤ (leg out r).length - 3)).trans hcap
  · refine (SCGeom.mem_armsTo _).mpr ⟨hA,hl,?_⟩
    rw [List.getLast?_eq_some_getLast (Walks.ne_nil_of_head hhead)]
    rfl
  · simpa [List.map_map,Function.comp_def,vDec_vEnc] using hpref.map (vDec x.P)

private theorem unshortened_zero (η : D6.Sample L p x) (I : IRec2 d) (r : RowD)
    (hm : r.ch = .mat) (i : D6.Index d x.t)
    (h : ∀ n, unitAtDepth L p x w η I r i n none = 0) :
    unitBefore L p x w η I r i = 0 := by
  simp only [unitBefore,hm]
  split
  · split
    · exact h _
    · rfl
  · generalize D4.lowRange L r = N
    generalize r.term = a
    cases a <;> simp [SC.KID.RowSplitKind.termVal,h]

private theorem change_zero (η : D6.Sample L p x) (hd : 2 ≤ d) (v : ℂ)
    {idx : D6.Index d x.t} (hi : D6.index x I q = some idx)
    (hz : ∀ t, unitAtDepth L p x w η I q.1 idx q.1.rho t = 0)
    (hc : ∃ A, unitChange L p x η (P7.ask x w hd (I,q)) A v ≠ 0) : False := by
  obtain ⟨A,hA⟩ := hc
  exact hA (by simp only [unitChange,P7.ask,hi,Option.getD_some,hz,sub_zero])

/-- A contributing row fixes the root time by the head of its main leg.
This also works for named rows and does not require the slot to be ordinary. -/
private theorem time_eq (hd : 2 ≤ d) (η : D6.Sample L p x) (v : ℂ) (hw : x.P.live w)
    (hj : q.1.pos ≤ x.t) (hm : q.1.ch = .mat)
    (hhead : (D4.mainLeg q.1).head? = some (vEnc (D6.vertex x w q.1.pos)))
    {idx : D6.Index d x.t} (hi : D6.index x I q = some idx)
    (hf : unitFixedRow L p x w hd η (I,q) ≠ 0)
    (hc : q.1.term = .z4 → ∃ A, unitChange L p x η (P7.ask x w hd (I,q)) A v ≠ 0) :
    (D6.actual x w L (D6.observed x L p η).status).F.pos idx = q.1.pos := by
  let t := ((D6.physical x w idx).map Prod.fst).getD idx.st
  have ht : t ≤ x.t := by
    unfold t
    cases hh : D6.physical x w idx with
    | none =>
      change idx.st ≤ x.t
      cases idx with
      | inl i => exact Nat.le_of_lt_succ i.1.isLt
      | inr i => exact Nat.le_of_lt_succ i.1.isLt
    | some a =>
      obtain ⟨j,s⟩ := a
      exact altAgyR2.d6_physical_pos_le x w idx hh
  change t = q.1.pos
  by_contra hne
  have no (n : ℕ) (b : D8.Deform d) : unitAtDepth L p x w η I q.1 idx n b = 0 := by
    simp only [unitAtDepth,hm]
    refine sum_eq_zero fun z _ => if_neg ?_
    intro ha
    simp only [D8.arm,SCShort.armOf] at ha
    split at ha
    · simp only [Option.map_some,Option.some.injEq] at ha
      have he := congrArg List.head? ha
      rw [hhead] at he
      change some (vEnc (D6.vertex x w t)) = some (vEnc (D6.vertex x w q.1.pos)) at he
      exact hne (SCB25.bareVtx_inj x.P w ((SC.KID.bare_path_simple x.P w).1 hw) t q.1.pos ht hj
        (Geo.vEnc_inj x (Option.some.inj he)))
    · contradiction
  by_cases hz : q.1.term = .z4
  · exact change_zero η hd v hi (no _) (hc hz)
  have hu := unshortened_zero η I q.1 hm idx (fun n => no n none)
  exact hf (by simp [unitFixedRow,hi,hz,hu])

private theorem too_shallow (η : D6.Sample L p x) (I : IRec2 d) (r : RowD)
    (hm : r.ch = .mat) (hsh : Geo.LegShape x w r.pos s r) (e : RowX d)
    (idx : D6.Index d x.t) (n : ℕ) (out : Bool)
    (hn : n < (leg out r).length - 3) (b : D8.Deform d) :
    unitAtDepth L p x w η I r idx n b = 0 := by
  have ht : (D8.T0D (D8.slot x w idx n)).mx ≤ 1 + n :=
    P7.tree_height x ⟨w, I, ({r with rho := n}, e), idx⟩
  have height : (D8.layout x (D6.Grid L p x) (D8.slot x w idx n) b).mx ≤ 1 + n := by
    cases b with
    | none => exact ht
    | some g => exact (SCShort.mx_shortAt_le _ _ g.1).trans ht
  have main (h : n < (D4.mainLeg r).length - 3) :
      unitAtDepth L p x w η I r idx n b = 0 := by
    simp only [unitAtDepth,hm]
    refine sum_eq_zero fun z hz => if_neg ?_
    intro ha
    have hl := altAgyR2.arm_length_eq x _ ha
    have hm' : z.length < (D8.layout x (D6.Grid L p x) (D8.slot x w idx n) b).mx :=
      S1.D1.length_lt_mx hz
    omega
  cases out with
  | true => exact main hn
  | false =>
    change n < (D4.testLeg r).length - 3 at hn
    rcases P1b.testLeg_cases r with ⟨T,hT,htest,_⟩ | ⟨_,htest⟩
    · rw [htest] at hn
      simp only [unitAtDepth,hm]
      refine sum_eq_zero fun z _ => ?_
      split
      · rename_i hA
        have hremote := hsh.remote T hT _ (Cut.arm_last x hA)
        have hno : ¬ ∃ γ ∈ D8.terminals x (D6.Grid L p x) (D8.slot x w idx n) b,
            D8.occEdgeD (D8.slot x w idx n) γ = D4.undart x (r.matIO.getD (0,0)).2 ∧
            D8.arm x (D8.slot x w idx n) γ = r.legs[1]? := by
          rintro ⟨γ,hγ,_,hg⟩
          rw [hT] at hg
          have hlen := altAgyR2.arm_length_eq x _ hg
          have hb : γ.length ≤ (D8.layout x (D6.Grid L p x) (D8.slot x w idx n) b).mx :=
            SCShort.length_le_mx_of_mem_leaves (mem_filter.mp hγ).1
          omega
        cases h : r.alt with
        | none => simp [D8.endpoint,h,unitOutput,hm,hremote,hno]
        | some u => rcases u with ⟨l,c⟩; simp [D8.endpoint,h,unitOutput,hm,hremote,hno]
      · rfl
    · rw [htest] at hn
      exact main hn

private theorem length_low (hM : 1 ≤ L.M)
    (h₀ : q₀ ∈ D4.atSlot L x w wd q.1.pos name s) (hs : S3w.Same q₀ q)
    (hm : q.1.ch = .mat) (out : Bool) :
    (leg out q.1).length - 3 ≤ D4.lowRange L q.1 := by
  have hshort : D4.short q₀.1 = true := by simp [D4.short,← hs.ch,hm]
  have hm0 : D4.mainLeg q₀.1 ∈ q₀.1.legs := by
    have hlen := (G9.atSlot_spec h₀ hshort).1
    unfold D4.mainLeg
    cases h : q₀.1.legs with
    | nil => simp [h] at hlen
    | cons => simp
  have he : leg out q.1 = leg out q₀.1 := by unfold leg D4.testLeg D4.mainLeg; rw [hs.legs]
  rw [he]
  have hleg : leg out q₀.1 ∈ q₀.1.legs := by
    cases out with
    | true => exact hm0
    | false =>
      change D4.testLeg q₀.1 ∈ q₀.1.legs
      rcases P1b.testLeg_cases q₀.1 with ⟨_,_,h,m⟩ | ⟨_,h⟩
      · exact h.symm ▸ m
      rw [h]
      exact hm0
  obtain ⟨pin,A,hA,ha⟩ := (Geo.atSlot_shape x w h₀).1.legs _ hleg
  rw [ha] at hleg ⊢
  rw [List.length_map]
  have htraj := (P25.Volume.slot_legs L x w wd q.1.pos name s q₀ h₀).2
  have hl := P25.altAgy.RowsZ4Bounds.arms_leg_len_le x w _ _ _ hA
  rw [List.length_map] at hl
  have hlen : A.length ≤ q.1.traj + 3 := by
    rw [hs.traj,htraj]
    exact hl.trans (Nat.add_le_add_right
      (P25.altAgy.RowsZ4Bounds.legEdges_card_le_legsEdgeCount hleg) _)
  unfold D4.lowRange SCStops.Ng
  let N := 1 + SCStops.gOf 3 (q.1.traj + (q.1.alt.map Prod.fst).getD 0)
  have hn : A.length - 3 ≤ N := by unfold N SCStops.gOf; omega
  exact hn.trans ((Nat.le_mul_of_pos_left N hM).trans (Nat.le_add_right _ _))

/-- Eligibility at both matrix ports. The depth may be shortened by a
Z4 term, so both evaluations of that term are subject to the same cap. -/
theorem of_slot (hd : 2 ≤ d) (η : D6.Sample L p x) (v : ℂ) (hw : x.P.live w)
    (hM : 1 ≤ L.M) (hCm : L.Cm = CmT) (hj : q.1.pos ≤ x.t)
    (h₀ : q₀ ∈ D4.atSlot L x w wd q.1.pos name s) (hs : S3w.Same q₀ q)
    (hm : q.1.ch = .mat)
    (hf : unitFixedRow L p x w hd η (I,q) ≠ 0)
    (hc : q.1.term = .z4 → ∃ A, unitChange L p x η (P7.ask x w hd (I,q)) A v ≠ 0)
    (out : Bool) : eligible x w out q.1 := by
  have hsh := Geo.LegShape.of_eq x w (Geo.atSlot_shape x w h₀).1 hs.legs hs.matIO hs.ch
  have hhead : (D4.mainLeg q.1).head? = some (vEnc (D6.vertex x w q.1.pos)) := by
    rcases (D1.atSlot_legs h₀).2.2.2 with ⟨h,_⟩ | ⟨A,hA,hlegs⟩
    · rw [hs.ch,h] at hm
      contradiction
    have hmain : D4.mainLeg q.1 = A.map vEnc := by
      rcases hlegs with ⟨-,h1⟩ | ⟨-,h1|⟨_,_,h1,_⟩⟩ <;> rw [D4.mainLeg,hs.legs,h1] <;> rfl
    rw [hmain,List.head?_map,(leg_of_arm hw hj hA).head]
    rfl
  apply path_key (slot_path hw hj h₀ hs hm out) hj
  rw [← hCm]
  cases hi : D6.index x I q with
  | none => simp [unitFixedRow,hi] at hf
  | some idx =>
    have hp := time_eq hd η v hw hj hm hhead hi hf hc
    let rp := D6.actual x w L (D6.observed x L p η).status
    let H := Geo3.capHi x.P.GS (D6.vertex x w) L.Cm q.1.pos
    let S := (min (rp.F.R idx : ℕ∞) H).toNat
    let ρ := D6.cap x w L rp idx
    have hρ : (ρ : ℕ∞) ≤ H := by
      unfold ρ D6.cap Geo3.rhoN4 Probe3LEVELS.rhoCap
      change rp.F.pos idx = q.1.pos at hp
      rw [hp]
      exact (ENat.natCast_toNat_le_self _).trans ((min_le_right _ _).trans (min_le_left _ _))
    by_contra! hlt
    have h₁ : ρ < (leg out q.1).length - 3 := by exact_mod_cast hρ.trans_lt hlt
    have zero := too_shallow η I q.1 hm hsh q.2 idx
    by_cases hz : q.1.term = .z4
    · have hact : P7.Active L p x w hd (P7.Matrix.env L p x η (P7.Matrix.initial L p x))
          (I,q) := by
        by_contra hn
        exact hf (by simp [unitFixedRow,hi,hz,hn])
      have hr : q.1.rho = ρ := by
        have hr := hact.2.2.1
        simp only [P7.ask,hi,Option.getD_some] at hr
        exact hr
      apply change_zero η hd v hi _ (hc hz)
      rw [hr]
      exact zero ρ out h₁
    have ht := length_low hM h₀ hs hm out
    have hS : (S : ℕ∞) ≤ H := (ENat.natCast_toNat_le_self _).trans (min_le_right _ _)
    have h₂ : S < (leg out q.1).length - 3 := by exact_mod_cast hS.trans_lt hlt
    have h1 := zero ρ out h₁ none
    have h2 := zero S out h₂ none
    have hbefore : unitBefore L p x w η I q.1 idx ≠ 0 := by
      intro he
      exact hf (by simp [unitFixedRow,hi,hz,he])
    apply hbefore
    simp only [unitBefore,hm]
    split
    · split
      · exact h1
      · rfl
    · let g := SCStops.gOf 3 (q.1.traj + (q.1.alt.map Prod.fst).getD 0)
      let y := P7.Matrix.env L p x η (P7.Matrix.initial L p x)
      let ℓ := D8.first L p x w y idx g (rp.F.R idx) (g + L.block.Dc)
      exact u2_zero (fun n => unitAtDepth L p x w η I q.1 idx n none)
        ρ S ℓ (D4.lowRange L q.1) (rp.F.R idx) (h₁.trans_le ht) (h₂.trans_le ht) h1 h2 q.1.term

theorem of_placement (hd : 2 ≤ d) (η : D6.Sample L p x) (v : ℂ) (hw : x.P.live w)
    (hM : 1 ≤ L.M) (hCm : L.Cm = CmT) {c : List (Part d x.t)}
    (hdec : c ∈ D8.placements L p x w) {J : Part d x.t}
    (hJ : J ∈ c) (hq : q ∈ D4.rows J.recd) (hj : q.1.pos ≤ x.t) (hm : q.1.ch = .mat)
    (hf : unitFixedRow L p x w hd η (J.recd,q) ≠ 0)
    (hc : q.1.term = .z4 → ∃ A, unitChange L p x η (P7.ask x w hd (J.recd,q)) A v ≠ 0)
    (out : Bool) : eligible x w out q.1 := by
  obtain ⟨wd,nm,s,q₀,h₀,hs⟩ := P22.K.A2.CX.row_shape hdec hJ hq (by rw [hm]; simp)
  exact of_slot hd η v hw hM hCm hj h₀ hs hm hf hc out

theorem of_same {out : Bool} (hs : S3w.Same q₀ q) (h : eligible x w out q₀.1) :
    eligible x w out q.1 := by
  unfold eligible leg port D4.testLeg D4.mainLeg
  rw [hs.pos,hs.matIO,hs.legs]
  exact h

section Live
variable {m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (v : ℂ)
local notation "L₀" => (plan hd Q ε h)

/-- Apply this to the row tests supplied by the nonvanishing mass lemma.
The placement can contain both named and unnamed rows. -/
theorem of_live (hw : x.P.live w) (hr : 1 ≤ p.R) {c : List (Part d x.t)}
    (hdec : c ∈ D8.placements L₀ p x w) {J : Part d x.t}
    (hJ : J ∈ c) (hq : q ∈ D4.rows J.recd) (hm : q.1.ch = .mat)
    (hn : ∀ e ∈ P7.ordered x c, unitFixedRow L₀ p x w hd η e ≠ 0 ∧
      (e.2.1.term = .z4 → ∃ A, unitChange L₀ p x η (P7.ask x w hd e) A v ≠ 0))
    (out : Bool) : eligible x w out q.1 := by
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have hM : 1 ≤ (L₀).M := le_trans (by decide : 1 ≤ 4) (D0.stopSlope_ge hd)
  have hj := (P7.placement_info L₀ p x w hr hg hdec hJ hq).2.1
  obtain ⟨hf,hc⟩ := hn (J.recd,q)
    (List.mem_flatMap.mpr ⟨J,hJ,List.mem_map.mpr ⟨q,hq,rfl⟩⟩)
  exact of_placement hd η v hw hM rfl hdec hJ hq hj hm hf hc out

end Live

end CritFPTAS.CA1V2J.P16.P16K3.ReqMatPorts
end
