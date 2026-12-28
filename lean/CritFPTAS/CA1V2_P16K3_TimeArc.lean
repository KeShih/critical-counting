import CritFPTAS.CA1V2_P16K3_TimeSlot
import CritFPTAS.CA1V2_P16K3_TimeGeo
import CritFPTAS.CA1V2_P16K3_TimeExt
import CritFPTAS.CA1V2_P16K3_ArrowMatrixContact
import CritFPTAS.CA1V2_P16K3_ArrowSharp

/-! # Capped arms for each observed edge of a fixed time profile

Only positive measure labels need geometric witnesses. A receiver uses a
fixed prefix in every ordinary contact. A shifted contact uses only the
receiver's pivot mass. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.TimeGeo
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K P16K2Skeptic.DartCX
open Arrow TimeMode altAgy altAgy.W2 ConcreteC P7K SC.Hrel SCGeom
open ConcreteCA1.L (CmT)
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 4096

variable {d m : ℕ}
section Length
variable {x : Instc d} {w : Word d x.t}
local notation "X₀" => (P2cx.backbone x w)

def Capped (x : Instc d) (w : Word d x.t) (j r : ℕ) (A : List x.V) : Prop :=
  IsArm (P2cx.backbone x w) j A ∧ A.length = r+1 ∧ j ∈ Jcap (P2cx.backbone x w) CmT 2 r

theorem Capped.take {j r l : ℕ} {A : List x.V}
    (ha : Capped x w j r A) (hl : l ≤ r) : Capped x w j l (A.take (l+1)) := by
  obtain ⟨⟨hh,hn,hc,hp⟩,he,hj⟩ := ha
  refine ⟨⟨?_,hn.take,hc.take _,?_⟩,?_,?_⟩
  · rw [List.head?_take, if_neg (by omega),hh]
  · intro h1 h2
    cases l with
    | zero => simp at h2
    | succ l =>
      rw [List.getElem?_take_of_lt (by omega : 1 < l+1+1)] at h2
      exact hp h1 h2
  · rw [List.length_take,he,min_eq_left (by omega)]
  · exact mem_filter.mpr ⟨(mem_filter.mp hj).1,
      (ENat.natCast_le_natCast.mpr (Nat.sub_le_sub_right hl 2)).trans (mem_filter.mp hj).2⟩

theorem point (j : Fin x.t) :
    Capped x w j.val 0 [bareVtx x.P w j.val] := by
  refine ⟨⟨rfl,by simp,by simp,by simp⟩,rfl,
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le j.isLt.le),?_⟩⟩
  simp

theorem paths (hw : (x.P.bareRun w).isSome) {L : Plan d} {j : Fin x.t} {s : Fin d}
    {q : D4.Inc d} (hq : q ∈ D4.atSlot L x w j.val j.val none s) (hn : q.1.ch ≠ .fore) :
    IsArm X₀ j.val (MatJoint.arm x true q) ∧
    IsArm X₀ j.val (MatJoint.arm x false q).dropLast ∧
    2 ≤ (D4.testLeg q.1).length := by
  obtain ⟨_,_,_,⟨h,_⟩ | ⟨A,ha,h⟩⟩ := S1.D1.atSlot_legs hq
  · contradiction
  have hma := P2cx.isArm_bare hw j.isLt.le ha
  have hta := pin_drop_arm hw j.isLt.le ha
  obtain ⟨y,l,_,he⟩ := S1.D1.arms_start x w ha
  change IsArm X₀ j.val ((D4.mainLeg q.1).map (vDec x.P)) ∧
    IsArm X₀ j.val ((D4.testLeg q.1).map (vDec x.P)).dropLast ∧ _
  rcases h with ⟨_,he'⟩ | ⟨_,he' | ⟨B,hb,he',_⟩⟩
  · simp [D4.mainLeg,D4.testLeg,he',List.map_map,Function.comp_def,vDec_vEnc,hma,hta]
    simp [he]
  · simp [D4.mainLeg,D4.testLeg,he',List.map_map,Function.comp_def,vDec_vEnc,hma,hta]
    simp [he]
  · have htb := pin_drop_arm hw j.isLt.le hb
    obtain ⟨z,k,_,hf⟩ := S1.D1.arms_start x w hb
    simp [D4.mainLeg,D4.testLeg,he',List.map_map,Function.comp_def,vDec_vEnc,hma,htb]
    simp [hf]

end Length

variable {hd : 2 ≤ d} {Q : Quadrature d m} {ε : ℝ} {h : 0 < ε} {p : Par}
    {x : Instc d} {w : Word d x.t} {η : D6.Sample (plan hd Q ε h) p x}
local notation "X₀" => (P2cx.backbone x w)
local notation "M₀" => (Multi.Signal.divisor hd Q ε h p x w η)
local notation "K₀" => (32 * (d:ℝ) * ((d:ℝ)+1)^3)

variable {b c : Mode} {μ ν : ↥(labelMenu (plan hd Q ε h) x w) → ℝ}
    (hw : (x.P.bareRun w).isSome) (hb : Slot hd Q ε h p x w η b μ)

include hb
theorem Slot.cap (i : ↥(labelMenu (plan hd Q ε h) x w)) (hi : 0 < μ i) (hn : b.ch ≠ .fore)
    (Y : List ℕ) (hy : Y = D4.mainLeg i.val.2.2.1 ∨ b.ch = .mat ∧ Y = D4.testLeg i.val.2.2.1) :
    i.val.1.val ∈ Jcap X₀ CmT 2 (Y.length - 1) := by
  obtain ⟨_,I,hI,hc,ho,hm,q,hq,hne⟩ := hb.occurs i hi
  have hu := hm.labels.2.2 q hq
  have hp : q.1.pos = i.val.1.val := by
    have hh := (S1.D1.atSlot_legs ((mem_labelMenu i.val).mp i.property)).2.1
    rw [← hu] at hh
    exact hh
  have hch : q.1.ch = b.ch := by
    have hh := hm.chan
    rw [← hu] at hh
    exact hh
  rw [← hu] at hy
  rw [← hp]
  by_cases hm' : b.ch = .mat
  · have H := hc.leg_cap hd η (le_trans (by decide : 1 ≤ 4) (D0.stopSlope_ge hd))
      ho hI hq.1 (hch.trans hm') Y (hy.imp_right And.right) hne
    refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le H.1),?_⟩
    rw [show Y.length - 1 - 2 = Y.length - 3 by omega]
    exact H.2
  have hdm : D4.demand q.1 := by
    simp only [D4.demand,decide_eq_true_eq,hch]
    have hstop := hb.valid.chan
    cases h' : b.ch with
    | fore => exact (hn h').elim
    | stop => exact (hstop h').elim
    | phys => exact Or.inl rfl
    | aux => exact Or.inr rfl
    | mat => exact (hm' h').elim
  have hr : Arrow.rowMajor hd Q ε h p x w η M₀ (I.recd,q) ≠ 0 := by
    unfold Arrow.rowMajor Arrow.rebate
    refine mul_ne_zero (norm_ne_zero_iff.mpr hne) ?_
    split
    · exact (inv_pos.mpr (Multi.Signal.divisor_pos hd Q ε h p x w η _)).ne'
    · exact one_ne_zero
  have H := mem_filter.mp (Arrow.scalar_gate hd Q ε h p x w η hc ho hI hq.1 hdm hr)
  have hy' : Y = D4.mainLeg q.1 := hy.resolve_right (fun he => hm' he.1)
  subst Y
  exact mem_filter.mpr ⟨H.1,(ENat.natCast_le_natCast.mpr
    (by omega : (D4.mainLeg q.1).length - 1 - 2 ≤ (D4.mainLeg q.1).length - 1 - 1)).trans H.2⟩

include hw
theorem Slot.main (i : ↥(labelMenu (plan hd Q ε h) x w)) (hi : 0 < μ i) (hn : b.ch ≠ .fore) :
    Capped x w i.val.1.val b.R (MatJoint.arm x true i.val.2.2) := by
  obtain ⟨_,_,_,_,_,hm,_⟩ := hb.occurs i hi
  have ha := (paths hw (j:=i.val.1) ((mem_labelMenu _).mp i.property)
    (fun hz => hn (hm.chan.symm.trans hz))).1
  refine ⟨ha,?_,hm.main ▸ hb.cap i hi hn (D4.mainLeg i.val.2.2.1) (Or.inl rfl)⟩
  have hn' : MatJoint.arm x true i.val.2.2 ≠ [] := by
    intro h0
    have hh := ha.1
    rw [h0] at hh
    contradiction
  have he : (MatJoint.arm x true i.val.2.2).length - 1 = b.R := by
    change ((D4.mainLeg i.val.2.2.1).map (vDec x.P)).length - 1 = _
    rw [List.length_map,hm.main]
  have := List.length_pos_iff.mpr hn'
  omega

theorem Slot.test (i : ↥(labelMenu (plan hd Q ε h) x w)) (hi : 0 < μ i) (hmat : b.ch = .mat) :
    Capped x w i.val.1.val (b.T - 1) (MatJoint.arm x false i.val.2.2).dropLast := by
  have hn : b.ch ≠ .fore := by simp [hmat]
  obtain ⟨_,_,_,_,_,hm,_⟩ := hb.occurs i hi
  have ha := paths hw (j:=i.val.1) ((mem_labelMenu _).mp i.property)
    (fun hz => hn (hm.chan.symm.trans hz))
  refine ⟨ha.2.1,?_,?_⟩
  · change ((D4.testLeg i.val.2.2.1).map (vDec x.P)).dropLast.length = _
    rw [List.length_dropLast,List.length_map]
    have := ha.2.2
    have := hm.test
    omega
  · have H := hb.cap i hi hn (D4.testLeg i.val.2.2.1) (Or.inr ⟨hmat,rfl⟩)
    rw [hm.test] at H
    exact mem_filter.mpr ⟨(mem_filter.mp H).1,(ENat.natCast_le_natCast.mpr
      (Nat.sub_le_sub_right (Nat.sub_le b.T 1) 2)).trans (mem_filter.mp H).2⟩

theorem Slot.extension (side : Bool) (A : ↥(labelMenu (plan hd Q ε h) x w) → List x.V)
    (hs : side = false → b.ch = .mat)
    (hf : b.ch = .fore → ∀ i, 0 < μ i → A i = [bareVtx x.P w i.val.1.val])
    (hp : b.ch ≠ .fore → ∀ i, 0 < μ i → A i <+: MatJoint.arm x side i.val.2.2) :
    HExt d K₀ A μ := by
  by_cases hfo : b.ch = .fore
  · exact fore_ext hd hw μ A hb.nn (hf hfo) (hb.forecast hfo)
  have hz : b.term ≠ .z4 := by
    rcases hb.valid.terms with h' | h' | ⟨_,h'⟩ <;> simp [h']
  by_cases hmat : b.ch = .mat
  · refine matrix_ext hd hw side μ A b.alt b.term b.R b.T b.a hb.nn ?_
    intro i hi
    obtain ⟨_,_,_,_,_,hm,_⟩ := hb.occurs i hi
    exact ⟨hm.chan.trans hmat,hm.alt,hm.term hfo,(fun h' => hz ((hm.term hfo).symm.trans h')),
      hm.main,hm.test,hm.common,hp hfo i hi,hb.nominal_le hfo i hi⟩
  have hside : side = true := by
    cases side with
    | false => exact (hmat (hs rfl)).elim
    | true => exact rfl
  subst side
  refine scalar_ext hd hw μ A b.alt b.term b.R hb.nn ?_
  intro i hi
  obtain ⟨_,_,_,_,_,hm,_⟩ := hb.occurs i hi
  have hdm : D4.demand i.val.2.2.1 := by
    simp only [D4.demand,decide_eq_true_eq,hm.chan]
    cases h' : b.ch with
    | fore => exact (hfo h').elim
    | stop => exact (hb.valid.chan h').elim
    | phys => exact Or.inl rfl
    | aux => exact Or.inr rfl
    | mat => exact (hmat h').elim
  refine ⟨hdm,hm.alt,hm.term hfo,(fun h' => hz ((hm.term hfo).symm.trans h')),
    hm.main,hp hfo i hi,(hb.nominal_le hfo i hi).trans ?_⟩
  have hd' : 1 ≤ (d:ℝ) := by exact_mod_cast show 1 ≤ d by omega
  have hm' : b.R ≤ b.m := by
    unfold Mode.m
    have := hb.valid.right
    omega
  exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ hd') hm'

theorem Slot.send (hn : b.ch ≠ .fore) :
    Arms x w K₀ b.sendLen (fun i : ↥(labelMenu (plan hd Q ε h) x w) => i.val.1) μ (fun i => sendArm x i.val) := by
  refine ⟨hb.nn,?_,hb.extension hw (if b.ch = .mat then false else true) _ ?_ ?_ ?_⟩
  · intro i hi
    obtain ⟨_,_,_,_,_,hm,_⟩ := hb.occurs i hi
    simp only [Mode.sendLen,sendArm,hm.chan]
    split
    · exact hb.test hw i hi (by assumption)
    · exact hb.main hw i hi hn
  · intro h'
    split at h'
    · assumption
    · contradiction
  · exact fun h' => (hn h').elim
  · intro _ i hi
    obtain ⟨_,_,_,_,_,hm,_⟩ := hb.occurs i hi
    simp only [sendArm,hm.chan]
    split
    · rw [List.dropLast_eq_take]
      exact List.take_prefix _ _
    · exact List.prefix_refl _

theorem Slot.recv {z : Port} (hz : z.Legal b) :
    Arms x w K₀ z.depth (fun i : ↥(labelMenu (plan hd Q ε h) x w) => i.val.1) μ (fun i => z.arm x w i.val) := by
  let side : Bool := match z with | .test _ => false | _ => true
  refine ⟨hb.nn,?_,hb.extension hw side _ ?_ ?_ ?_⟩
  · intro i hi
    obtain ⟨_,_,_,_,_,hm,_⟩ := hb.occurs i hi
    by_cases hf : b.ch = .fore
    · have hl : i.val.2.2.1.legs = [] := by
        have hs := (S1.D1.atSlot_legs ((mem_labelMenu i.val).mp i.property)).2.2.2
        rw [hm.chan,hf] at hs
        simpa using hs
      have hR : b.R = 0 := by rw [← hm.main]; simp [D4.mainLeg,hl]
      have hd' : z.depth = 0 := by
        cases z <;> simp [Port.Legal,Port.depth,hf,hR] at hz ⊢
        exact hz
      simp only [Port.arm,hm.chan,hf,if_true,hd']
      exact point i.val.1
    simp only [Port.arm,hm.chan,if_neg hf]
    cases z with
    | none => exact False.elim hz
    | main n => exact (hb.main hw i hi hf).take hz
    | shift e => exact (hb.main hw i hi hf).take (Nat.zero_le _)
    | test n =>
      obtain ⟨hmat,hN⟩ := hz
      have ht := hb.test hw i hi hmat
      have he := ht.2.1
      rw [List.length_dropLast] at he
      have hk := ht.take hN
      rw [List.dropLast_eq_take,List.take_take,min_eq_left (by omega)] at hk
      exact hk
  · intro hs
    cases z <;> simp [side] at hs
    exact hz.1
  · intro hf i hi
    obtain ⟨_,_,_,_,_,hm,_⟩ := hb.occurs i hi
    simp only [Port.arm,hm.chan,hf,if_true]
  · intro hf i hi
    obtain ⟨_,_,_,_,_,hm,_⟩ := hb.occurs i hi
    simp only [Port.arm,hm.chan,if_neg hf]
    cases z <;> exact List.take_prefix _ _

theorem Slot.arc (hc : Slot hd Q ε h p x w η c ν)
    {D : ℕ} {z : Port} {A : ↥(labelMenu (plan hd Q ε h) x w) → ↥(labelMenu (plan hd Q ε h) x w) → ℝ}
    (hn : b.ch ≠ .fore) (hz : z.Legal c) (hA : ∀ i j, 0 ≤ A i j)
    (he : ∀ i j, 0 < A i j → 0 < μ i ∧ 0 < ν j ∧ A i j ≤ 1 ∧
      z.Contact x w D i.val.1.val (sendArm x i.val) j.val) :
    Arc x w D K₀ b.sendLen z.depth
      (fun i : ↥(labelMenu (plan hd Q ε h) x w) => i.val.1)
      (fun i : ↥(labelMenu (plan hd Q ε h) x w) => i.val.1) μ ν A := by
  have hμ := hb.send hw hn
  have hν := hc.recv hw hz
  have h' (i j) (ha : A i j ≠ 0) := he i j (lt_of_le_of_ne (hA i j) ha.symm)
  cases z with
  | none => exact False.elim hz
  | main n => exact .un hμ hν h'
  | test n => exact .un hμ hν h'
  | shift e => exact .sh_sub hμ e hc.nn hν.piv h' rfl

end CritFPTAS.CA1V2J.P16.P16K3.TimeGeo
end
