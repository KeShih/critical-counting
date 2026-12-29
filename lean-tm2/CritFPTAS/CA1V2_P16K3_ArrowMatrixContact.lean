import CritFPTAS.CA1V2_P16K3_DartKeys
import CritFPTAS.CA1V2_P16K3_ArrowLabel
import CritFPTAS.CA1V2_P16K3_MatPorts

/-! Removing the last edge of a pinned path gives a simple arm.
A shared dart then keeps the two endpoints at distance at most two. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset Function AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open Predict P16K P16K.P2cx P7K P7K.S1 P16K2Skeptic.DartCX P22.K.A2.CX ConcreteC
open ConcreteCA1.L (CmT)
open private MatJoint.layer_overlap from CritFPTAS.CA1V2_P16K3_MatPorts
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {d : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {c : List (Part d x.t)} {f e : D4.Inc d}
  {u v : CanonPart d x.t}

theorem drop_adj {B : List x.V} (hch : B.IsChain x.P.GS.Adj) (hlen : 2 ≤ B.length) :
    x.P.GS.edist (B.dropLast.getLast?.getD x.P.root) (B.getLast?.getD x.P.root) ≤ 1 := by
  have hn : B ≠ [] := List.length_pos_iff.mp (by omega)
  have hn' : B.dropLast ≠ [] := List.length_pos_iff.mp (by rw [List.length_dropLast]; omega)
  have hs : (B.dropLast ++ [B.getLast hn]).IsChain x.P.GS.Adj := by
    rw [List.dropLast_append_getLast]
    exact hch
  rw [List.getLast?_eq_some_getLast hn',List.getLast?_eq_some_getLast hn]
  exact SimpleGraph.edist_le_one_iff_adj_or_eq.mpr (Or.inl
    ((List.isChain_append.mp hs).2.2 _ (List.getLast?_eq_some_getLast hn') _ rfl))

theorem pin_drop_arm {j : ℕ} {s : Fin d} {pin : Bool} {B : List x.V}
    (hw : (x.P.bareRun w).isSome) (hj : j ≤ x.t) (ha : B ∈ D4.arms x w j s pin) :
    SC.Hrel.IsArm (P2cx.backbone x w) j B.dropLast := by
  obtain ⟨y,l,hroot,hb'⟩ := D1.arms_start x w ha
  have hleg := MatJoint.leg_props x w hw hj (s := s) (L := B.map vEnc) ⟨pin,B,ha,rfl⟩
  have hd : MatJoint.decode x (B.map vEnc) = B := by
    simp [MatJoint.decode,List.map_map,Function.comp_def,vDec_vEnc]
  rw [hd] at hleg
  obtain ⟨hnd,hchain,_⟩ := hleg
  have hy : B.head? = some (D6.vertex x w j) := by rw [hb']; rfl
  have hlen : 2 ≤ B.length := by rw [hb']; simp
  have hn : B.dropLast.head? = some (D6.vertex x w j) := by
    rw [List.dropLast_eq_take,List.head?_take,if_neg (by omega),hy]
  refine ⟨hn,hnd,?_,?_⟩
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
    have hs := Geo.slotRoot_slots x w hroot
    rw [if_neg (by omega : j ≠ 0)] at hs
    rw [hb'] at hm
    exact (x.P.slot_adj _ _ _ _ hs).2 hm.symm

theorem Context.matrix_drop (hd : 2 ≤ d) (η : D6.Sample L p x) (hc : Context L p x w c)
    (hM : 1 ≤ L.M) (hCm : L.Cm = CmT) (hD : 1 ≤ L.block.Dc)
    (ho : isOpt L p x c) (hw : (x.P.bareRun w).isSome)
    (hu : u ∈ records L p c) (hv : v ∈ records L p c) (hp : Parent u v)
    (hf : MatrixEnd u f) (he : MatrixEnd v e)
    (hnf : unitFixedRow L p x w hd η (u.core.recd, f) ≠ 0)
    (hne : unitFixedRow L p x w hd η (v.core.recd, e) ≠ 0) :
    let X := P2cx.backbone x w
    let A := (MatJoint.arm x false f).dropLast
    let B := MatJoint.arm x true e
    let a := (D4.testLeg f.1).length - 1 - 1
    let b := (D4.mainLeg e.1).length - 1
    SC.Hrel.IsArm X f.1.pos A ∧ A.length = a + 1 ∧ f.1.pos ∈ SCGeom.Jcap X CmT 2 a ∧
    SC.Hrel.IsArm X e.1.pos B ∧ B.length = b + 1 ∧ e.1.pos ∈ SCGeom.Jcap X CmT 2 b ∧
    SC.Hrel.RelUn X (L.block.Dc+1) f.1.pos A e.1.pos B ∧
    MatJoint.length f.1 ≤ a + ((D4.mainLeg f.1).length - 1) := by
  obtain ⟨_,g,hg,_,hiq,hun,hta,htb⟩ := hc.matrix_link ho hu hv hp hf
  have hge := hc.end_unique ho hv hg he
  subst g
  rw [hiq] at htb
  obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  obtain ⟨I,hI,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  have hA := hc.leg_cap hd η hM ho hI he.1.1 he.2 (D4.mainLeg e.1) (Or.inl rfl) hne
  have hB := hc.leg_cap hd η hM ho hJ hf.1.1 hf.2 (D4.testLeg f.1) (Or.inr rfl) hnf
  obtain ⟨_,_,A,hA',hmain,_⟩ :=
    matrix_label (hc.decorate (List.ne_nil_of_mem hI)) hI he.1.1 he.2
  have hArm := P2cx.isArm_bare hw hA.1 hA'
  have ha : A ∈ Walks.pfrom x.P.GS (D6.vertex x w e.1.pos) :=
    Walks.mem_pfrom.mpr ⟨hArm.1,hArm.2.1,hArm.2.2.1⟩
  have heq : lastSite x (D4.mainLeg e.1) = A.getLast?.getD x.P.root := by
    rw [hmain,lastSite,List.getLast?_map]
    cases A.getLast? <;> simp [vDec_vEnc]
  have hs : D4.short f.1 = true := by simp [D4.short,hf.2]
  have hm : D4.testLeg f.1 ∈ f.1.legs := by
    rcases P1b.testLeg_cases f.1 with ⟨_,_,h,m⟩ | ⟨_,h⟩
    · exact h.symm ▸ m
    rw [h]
    exact hc.main_mem hJ hf.1.1 hs
  obtain ⟨_,s,hsh⟩ := hc.label_data hJ hf.1.1 hs
  obtain ⟨pin,B,hB',htest⟩ := hsh.legs _ hm
  have hBrm := pin_drop_arm hw hB.1 hB'
  have hb : B.dropLast ∈ Walks.pfrom x.P.GS (D6.vertex x w f.1.pos) :=
    Walks.mem_pfrom.mpr ⟨hBrm.1,hBrm.2.1,hBrm.2.2.1⟩
  have hl : lastSite x (D4.testLeg f.1) = B.getLast?.getD x.P.root := by
    rw [htest,lastSite,List.getLast?_map]
    cases B.getLast? <;> simp [vDec_vEnc]
  have hpref : B.dropLast.map vEnc <+: D4.testLeg f.1 := by
    rw [htest,List.dropLast_eq_take]
    exact (List.take_prefix _ _).map _
  have hlen : 2 ≤ B.length := by
    obtain ⟨_,_,_,hb'⟩ := D1.arms_start x w hB'
    rw [hb']
    simp
  have hma : MatJoint.arm x true e = A := by
    change (D4.mainLeg e.1).map (vDec x.P) = A
    rw [hmain]
    simp [List.map_map,comp_def,vDec_vEnc]
  have hmb : MatJoint.arm x false f = B := by
    change (D4.testLeg f.1).map (vDec x.P) = B
    rw [htest]
    simp [List.map_map,comp_def,vDec_vEnc]
  dsimp only
  rw [hma,hmb]
  rw [hCm] at hA hB
  refine ⟨hBrm,?_,?_,hArm,?_,?_,?_,?_⟩
  · rw [List.length_dropLast,htest,List.length_map]
    omega
  · exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hB.1),
      (ENat.natCast_le_natCast.mpr (by omega :
        (D4.testLeg f.1).length - 1 - 1 - 2 ≤ (D4.testLeg f.1).length - 3)).trans hB.2⟩
  · have hh := List.length_pos_iff.mpr (Walks.ne_nil_of_head hArm.1)
    rw [hmain,List.length_map]
    omega
  · exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hA.1),
      (ENat.natCast_le_natCast.mpr (by omega :
        (D4.mainLeg e.1).length - 1 - 2 ≤ (D4.mainLeg e.1).length - 3)).trans hA.2⟩
  · have hd₁ := G9.incTags_edist htb hta
    rw [heq,hl] at hd₁
    have hdis : x.P.GS.edist (B.dropLast.getLast?.getD x.P.root) (A.getLast?.getD x.P.root) ≤
        ((L.block.Dc+1 : ℕ) : ℕ∞) := by
      have hcB := (MatJoint.leg_props x w hw hB.1 (s := s) (L := D4.testLeg f.1)
        ⟨pin,B,hB',htest⟩).2.1
      change (MatJoint.arm x false f).IsChain x.P.GS.Adj at hcB
      rw [hmb] at hcB
      have hdrop := drop_adj (x := x) hcB hlen
      refine SimpleGraph.edist_triangle.trans ((add_le_add hdrop hd₁).trans ?_)
      exact_mod_cast Nat.add_le_add_right hD 1
    rw [hmain] at hun
    rcases hun with ⟨hlt,h⟩|⟨hlt,h⟩
    · exact Or.inl (genuine_bare hw hlt hA.1 hb ha (earlier_prefix hpref (List.prefix_refl _) h) hdis)
    · rw [SimpleGraph.edist_comm] at hdis
      exact Or.inr (genuine_bare hw hlt hB.1 ha hb (earlier_prefix (List.prefix_refl _) hpref h) hdis)
  · obtain ⟨_,_,_,q,hq,hq'⟩ := hc.row_shape hJ hf.1.1 (by rw [hf.2]; decide)
    have hh := (MatJoint.layer_overlap hq (hq'.ch.symm.trans hf.2)).1
    have hcq : MatJoint.common f.1 = MatJoint.common q.1 := by
      exact congrArg (fun Z => MatJoint.common {f.1 with legs := Z}) hq'.legs
    unfold MatJoint.length
    omega

theorem Context.matrix_label_drop (hd : 2 ≤ d) (η : D6.Sample L p x) (hc : Context L p x w c)
    (hM : 1 ≤ L.M) (hCm : L.Cm = CmT) (hD : 1 ≤ L.block.Dc)
    (ho : isOpt L p x c) (hw : (x.P.bareRun w).isSome)
    (hu : u ∈ records L p c) (hv : v ∈ records L p c) (hp : Parent u v)
    (hf : MatrixEnd u f) (he : MatrixEnd v e)
    (hnf : unitFixedRow L p x w hd η (u.core.recd, f) ≠ 0)
    (hne : unitFixedRow L p x w hd η (v.core.recd, e) ≠ 0)
    {l l' : WireLabel d x.t} (hl : Labels u l) (hl' : Labels v l') :
    let X := P2cx.backbone x w
    let A := (MatJoint.arm x false l.2.2).dropLast
    let B := MatJoint.arm x true l'.2.2
    let a := (D4.testLeg l.2.2.1).length - 1 - 1
    let b := (D4.mainLeg l'.2.2.1).length - 1
    SC.Hrel.IsArm X l.1.val A ∧ A.length = a + 1 ∧ l.1.val ∈ SCGeom.Jcap X CmT 2 a ∧
    SC.Hrel.IsArm X l'.1.val B ∧ B.length = b + 1 ∧ l'.1.val ∈ SCGeom.Jcap X CmT 2 b ∧
    SC.Hrel.RelUn X (L.block.Dc+1) l.1.val A l'.1.val B ∧
    MatJoint.length l.2.2.1 ≤ a + ((D4.mainLeg l.2.2.1).length - 1) := by
  have h := hc.matrix_drop hd η hM hCm hD ho hw hu hv hp hf he hnf hne
  obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  obtain ⟨I,hI,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  have hp1 : f.1.pos = l.1.val := (hc.terminal_shape ho hJ hf.1).1.trans hl.1
  have hp2 : e.1.pos = l'.1.val := (hc.terminal_shape ho hI he.1).1.trans hl'.1
  rw [← hl.2.2 f hf.1,← hl'.2.2 e he.1,← hp1,← hp2]
  exact h

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
end
