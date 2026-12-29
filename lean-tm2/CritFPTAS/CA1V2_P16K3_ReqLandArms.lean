import CritFPTAS.CA1V2_P16K3_ReqLandG9
import CritFPTAS.CA1V2_P16K3_ArrowMatrixContact

/-! # Contact witnesses on actual terminal labels

Retain the depth checked by the first scalar landing while converting
its physical prefix to a simple geometric arm. A test-arm pin may lose
one edge at the endpoint. This costs at most one unit of distance and
can only decrease the receiving depth.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqLand
open Finset Function AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open Predict P16K P16K.P2cx P7K P7K.S1 P16K2Skeptic.DartCX P22.K.A2.CX ConcreteC
open Arrow (pin_drop_arm drop_adj)
open private MatJoint.layer_overlap from CritFPTAS.CA1V2_P16K3_MatPorts
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d : ℕ} {x : Instc d} {w : Word d x.t} {L : Plan d} {p : Par}
  {c : List (Part d x.t)} {I J : Part d x.t} {q y : D4.Inc d}
  {i j : ℕ} {A B : List x.V}

/-- A receiving prefix lies on the main arm or on the
distinctly present test arm of a matrix row. The latter can be
shortened by one more edge at the pin without increasing its depth. -/
theorem label_prefix (hc : c ∈ D8.placements L p x w)
    (hj : J ∈ c) (hy : y ∈ D4.rows J.recd) {F : List ℕ}
    (hn : y.1.ch ≠ .stop) (hp : ∃ l ∈ y.1.legs, F <+: l) :
    (∃ s, ∃ B ∈ D4.arms x w y.1.pos s false, D4.mainLeg y.1 = B.map vEnc ∧
      F <+: B.map vEnc) ∨
    (y.1.ch = .mat ∧ ∃ s, ∃ B ∈ D4.arms x w y.1.pos s true, D4.testLeg y.1 = B.map vEnc ∧
      F <+: B.map vEnc) := by
  obtain ⟨l,hl,hp⟩ := hp
  obtain ⟨wd,n,s,z,hz,hsm⟩ := row_shape hc hj hy hn
  rw [hsm.legs] at hl
  rcases (D1.atSlot_legs hz).2.2.2 with ⟨_,he⟩|⟨B,hB,hcases⟩
  · simp [he] at hl
  have hmain : D4.mainLeg y.1 = B.map vEnc := by
    rcases hcases with ⟨_,he⟩|⟨_,he|⟨_,_,he,_⟩⟩ <;> simp [D4.mainLeg,hsm.legs,he]
  by_cases he : l = B.map vEnc
  · exact .inl ⟨s,B,hB,hmain,he ▸ hp⟩
  rcases hcases with ⟨_,hlg⟩|⟨hm,hlg|⟨C,hC,hlg,_⟩⟩
  · simp [hlg,he] at hl
  · simp [hlg,he] at hl
  rw [hlg] at hl
  have h := List.mem_singleton.mp ((List.mem_cons.mp hl).resolve_left he)
  exact .inr ⟨hsm.ch.trans hm,s,C,hC,by simp [D4.testLeg,hsm.legs,hlg],h ▸ hp⟩

theorem prefix_relation (hw : (x.P.bareRun w).isSome)
    (hi : i ≤ x.t) (hj : j ≤ x.t)
    (hA : SC.Hrel.IsArm (P2cx.backbone x w) i A)
    (hB : B ∈ Walks.pfrom x.P.GS (D6.vertex x w j))
    {F : List ℕ} (hp : B.map vEnc <+: F)
    (hU : D4.unshifted L.block x w i j (A.map vEnc) F)
    (hd : x.P.GS.edist (lastSite x (A.map vEnc)) (lastSite x F) ≤ (L.block.Dc : ℕ∞))
    (he : x.P.GS.edist (B.getLast?.getD x.P.root) (lastSite x F) ≤ 1) :
    SC.Hrel.RelUn (P2cx.backbone x w) (L.block.Dc+1) i A j B := by
  have ha : A ∈ Walks.pfrom x.P.GS (D6.vertex x w i) :=
    Walks.mem_pfrom.mpr ⟨hA.1,hA.2.1,hA.2.2.1⟩
  have hdis : x.P.GS.edist (A.getLast?.getD x.P.root) (B.getLast?.getD x.P.root) ≤
      ((L.block.Dc+1 : ℕ) : ℕ∞) := by
    rw [last_encode] at hd
    rw [SimpleGraph.edist_comm] at he
    refine SimpleGraph.edist_triangle.trans ((add_le_add hd he).trans ?_)
    simp
  rcases hU with ⟨hlt,h⟩|⟨hlt,h⟩
  · exact .inl (genuine_bare hw hlt hj ha hB (earlier_prefix (List.prefix_refl _) hp h) hdis)
  rw [SimpleGraph.edist_comm] at hdis
  exact .inr (genuine_bare hw hlt hi hB ha (earlier_prefix hp (List.prefix_refl _) h) hdis)

theorem prefix_simple (ha : SC.Hrel.IsArm (P2cx.backbone x w) j B)
    {k : ℕ} (hk : 1 ≤ k) :
    B.take k ∈ Walks.pfrom x.P.GS (D6.vertex x w j) := by
  refine Walks.mem_pfrom.mpr ⟨?_,ha.2.1.take,ha.2.2.1.take k⟩
  rw [List.head?_take,if_neg (by omega)]
  exact ha.1

theorem shift_relation {k : ℕ} (hi : i ≤ x.t) (hk : k ≤ x.t)
    (hA : SC.Hrel.IsArm (P2cx.backbone x w) i A)
    (hsh : D4.shifted x w i (A.map vEnc) k)
    (hside : Side x w L.block.Dc k (lastSite x (A.map vEnc))) :
    SC.Hrel.G3Sh (P2cx.backbone x w) (L.block.Dc+1) i k A := by
  have hne := Walks.ne_nil_of_head hA.1
  rw [last_encode,List.getLast?_eq_some_getLast hne] at hside
  obtain ⟨O,⟨h1,h2,h3,h4,h5,h6⟩,hm⟩ := hside
  refine ⟨hi,hk,hA,⟨O,_,⟨h1,h2,h3,by omega,h5,h6⟩,List.getLast?_eq_some_getLast hne,hm⟩,?_⟩
  unfold D4.shifted at hsh
  rw [Cut.natural_map_vEnc] at hsh
  change i + Filter.natRun (D6.vertex x w) x.t i A ≠ k
  omega

theorem main_relation {s : Fin d} {F : List ℕ}
    (hw : (x.P.bareRun w).isSome) (hi : i ≤ x.t) (hj : j ≤ x.t)
    (hA : SC.Hrel.IsArm (P2cx.backbone x w) i A)
    (hB : B ∈ D4.arms x w j s false)
    (hU : D4.unshifted L.block x w i j (A.map vEnc) F)
    (hd : x.P.GS.edist (lastSite x (A.map vEnc)) (lastSite x F) ≤ (L.block.Dc : ℕ∞))
    (hne : F ≠ []) (hp : F <+: B.map vEnc) :
    ∃ n, n = F.length - 1 ∧ n ≤ B.length - 1 ∧
      SC.Hrel.RelUn (P2cx.backbone x w) (L.block.Dc+1) i A j (B.take (n+1)) := by
  have hlen := hp.length_le
  rw [List.length_map] at hlen
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero ((List.length_pos_iff.mpr hne).ne')
  have he : F = (B.take (n+1)).map vEnc := by
    have he := List.prefix_iff_eq_take.mp hp
    rwa [hn,← List.map_take] at he
  refine ⟨n,by omega,by omega,prefix_relation hw hi hj hA
    (prefix_simple (P2cx.isArm_bare hw hj hB) (by omega)) ?_ hU hd ?_⟩
  · rw [he]
  · rw [he,last_encode,SimpleGraph.edist_self]
    simp

theorem test_relation {s : Fin d} {F : List ℕ}
    (hw : (x.P.bareRun w).isSome) (hi : i ≤ x.t) (hj : j ≤ x.t)
    (hA : SC.Hrel.IsArm (P2cx.backbone x w) i A)
    (hB : B ∈ D4.arms x w j s true)
    (hU : D4.unshifted L.block x w i j (A.map vEnc) F)
    (hd : x.P.GS.edist (lastSite x (A.map vEnc)) (lastSite x F) ≤ (L.block.Dc : ℕ∞))
    (hne : F ≠ []) (hp : F <+: B.map vEnc) :
    ∃ n, n = min (F.length - 1) (B.length - 1 - 1) ∧ n ≤ B.length - 1 - 1 ∧
      SC.Hrel.RelUn (P2cx.backbone x w) (L.block.Dc+1) i A j (B.take (n+1)) := by
  have hlen := hp.length_le
  rw [List.length_map] at hlen
  have hpos : 2 ≤ B.length := by
    obtain ⟨_,_,_,he⟩ := D1.arms_start x w hB
    rw [he]; simp
  have hBrm := pin_drop_arm hw hj hB
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero ((List.length_pos_iff.mpr hne).ne')
  have he : F = (B.take (n+1)).map vEnc := by
    have he := List.prefix_iff_eq_take.mp hp
    rwa [hn,← List.map_take] at he
  by_cases hshort : n+1 < B.length
  · have hb := prefix_simple hBrm (show 1 ≤ n+1 by omega)
    rw [List.dropLast_eq_take,List.take_take,min_eq_left (by omega)] at hb
    refine ⟨n,by omega,by omega,prefix_relation hw hi hj hA hb ?_ hU hd ?_⟩
    · rw [he]
    · rw [he,last_encode,SimpleGraph.edist_self]
      simp
  rw [List.take_of_length_le (by omega)] at he
  have hb : B.dropLast ∈ Walks.pfrom x.P.GS (D6.vertex x w j) :=
    Walks.mem_pfrom.mpr ⟨hBrm.1,hBrm.2.1,hBrm.2.2.1⟩
  refine ⟨B.length-1-1,by omega,le_rfl,?_⟩
  rw [show B.length-1-1+1 = B.length-1 by omega,← List.dropLast_eq_take]
  refine prefix_relation hw hi hj hA hb ?_ hU hd ?_
  · rw [he,List.dropLast_eq_take]
    exact (List.take_prefix _ _).map _
  · rw [he,last_encode]
    have hleg := MatJoint.leg_props x w hw hj (s := s) (L := B.map vEnc) ⟨true,B,hB,rfl⟩
    have hb' : MatJoint.decode x (B.map vEnc) = B := by
      simp [MatJoint.decode,List.map_map,comp_def,vDec_vEnc]
    rw [hb'] at hleg
    exact drop_adj (x := x) hleg.2.1 hpos

/-- Scalar contact on the actual incidence pair. A named source (or any
non-D source) pays G9 at the chosen depth. Shifted hits have depth zero. -/
theorem scalar_arms (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hdc : 1 ≤ L.block.Dc)
    (hw : (x.P.bareRun w).isSome)
    (hc : c ∈ D8.placements L p x w) (hi : I ∈ c) (hq : q ∈ D4.rows I.recd)
    (hd : D4.demand q.1 = true) (hj : J ∈ c) (hy : y ∈ D4.rows J.recd)
    (hrc : q.2.rcv = some y.2.rid) (hn : J.recd.base.tkind ≠ .wall) :
    let X := P2cx.backbone x w
    let A := MatJoint.arm x true q
    let G := fun n => I.recd.base.tkind ≠ .D ∨ q.2.nm ≠ none →
        n ≤ L.block.S9 * ((D4.mainLeg q.1).length - 1 + L.block.K9)
    SC.Hrel.IsArm X q.1.pos A ∧
    ((∃ n, n ≤ (D4.mainLeg y.1).length - 1 ∧ G n ∧
      SC.Hrel.RelUn X (L.block.Dc+1) q.1.pos A y.1.pos
        (if y.1.ch = .fore then [SCB25.bareVtx x.P w y.1.pos] else
          (MatJoint.arm x true y).take (n+1))) ∨
     (∃ n, y.1.ch = .mat ∧ n ≤ (D4.testLeg y.1).length - 1 - 1 ∧ G n ∧
      SC.Hrel.RelUn X (L.block.Dc+1) q.1.pos A y.1.pos
        ((MatJoint.arm x false y).take (n+1))) ∨
     (∃ k ≤ x.t, ShiftWindow J.recd k ∧
        (firstOfWord J.recd.rx J.recd.base.tmark).map (·.rid) = some y.2.rid ∧
        (∃ n, q.1.wit = some (Nat.pair k n)) ∧
        SC.Hrel.G3Sh X (L.block.Dc+1) q.1.pos k A)) := by
  have hpi := (P7.placement_info L p x w hr hg hc hi hq).2.1
  have hpj := (P7.placement_info L p x w hr hg hc hj hy).2.1
  have hns : q.1.ch ≠ .stop := by intro he; simp [D4.demand,he] at hd
  obtain ⟨wd,nm,s,q₀,hslot,hsame⟩ := row_shape hc hi hq hns
  have hd₀ : D4.demand q₀.1 = true := by
    unfold D4.demand at hd ⊢
    rwa [hsame.ch] at hd
  obtain ⟨A,hA,hlegs,_⟩ := C1c.atSlot_demand hslot hd₀
  have heq := hsame.legs.trans hlegs
  have hmain : D4.mainLeg q.1 = A.map vEnc := by simp [D4.mainLeg,heq]
  have hma : MatJoint.arm x true q = A := by
    change (D4.mainLeg q.1).map (vDec x.P) = A
    rw [hmain]
    simp [List.map_map,comp_def,vDec_vEnc]
  have hArm := P2cx.isArm_bare hw hpi hA
  dsimp only
  rw [hma]
  refine ⟨hArm,?_⟩
  obtain ⟨a,D,f,r,_,_,hwit,_,_,_,hcase⟩ := scalar_face hr hg hdc hc hi hq hd hj hy hrc hn
  rcases hcase with ⟨hsh,hk,_,hwindow,hcar,hside⟩|⟨_,_,hface,_,_,hU,hdis,hpath,hg9⟩
  · refine .inr (.inr ⟨_,hk,hwindow,hcar,⟨r,hwit⟩,?_⟩)
    rw [hmain] at hsh hside
    exact shift_relation hpi hk hArm hsh hside
  rw [hmain] at hU hdis
  rcases hpath with ⟨hfore,hff⟩|⟨hne,hp⟩
  · refine .inl ⟨0,Nat.zero_le _,fun _ => Nat.zero_le _,?_⟩
    rw [if_pos hfore]
    rw [hff] at hU hdis
    have hb : [D6.vertex x w y.1.pos] ∈ Walks.pfrom x.P.GS (D6.vertex x w y.1.pos) :=
      Walks.mem_pfrom.mpr ⟨rfl,by simp,List.isChain_singleton _⟩
    exact prefix_relation hw hpi hpj hArm hb (List.prefix_refl _) hU hdis
      (by simp [lastSite,vDec_vEnc])
  have hy' := (S3w.rowFaces_carrier hface).2
  rcases label_prefix hc hj hy hy' hp with ⟨s',B,hB,hm,hpB⟩|⟨hm,s',B,hB,ht,hpB⟩
  · obtain ⟨n,he,hn',hrel⟩ := main_relation hw hpi hpj hArm hB hU hdis hne hpB
    have hnf : y.1.ch ≠ .fore := by
      obtain ⟨wd',nm',s'',z,hz,hs⟩ := row_shape hc hj hy hy'
      obtain ⟨l,hl,_⟩ := hp
      rw [hs.legs] at hl
      rw [hs.ch]
      rcases (D1.atSlot_legs hz).2.2.2 with ⟨_,h⟩|⟨_,_,⟨h|h,_⟩|⟨h,_⟩⟩
      · simp [h] at hl
      all_goals rw [h]; decide
    refine .inl ⟨n,?_,fun hu => hg9 hu n he.le,?_⟩
    · rwa [hm,List.length_map]
    rw [if_neg hnf]
    have hmb : MatJoint.arm x true y = B := by
      change (D4.mainLeg y.1).map (vDec x.P) = B
      rw [hm]
      simp [List.map_map,comp_def,vDec_vEnc]
    rwa [hmb]
  obtain ⟨n,he,hn',hrel⟩ := test_relation hw hpi hpj hArm hB hU hdis hne hpB
  refine .inr (.inl ⟨n,hm,?_,fun hu => hg9 hu n (he.le.trans (min_le_left _ _)),?_⟩)
  · rwa [ht,List.length_map]
  have hmb : MatJoint.arm x false y = B := by
    change (D4.testLeg y.1).map (vDec x.P) = B
    rw [ht]
    simp [List.map_map,comp_def,vDec_vEnc]
  rwa [hmb]

/-- Matrix contact for a real paired dart. Keep the entire receiving main
arm and remove the source test arm's last edge. -/
theorem matrix_arms (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hD : 1 ≤ L.block.Dc)
    (hw : (x.P.bareRun w).isSome) (hc : c ∈ D8.placements L p x w)
    {f e : D4.Inc d} (hJ : J ∈ c) (hf : f ∈ D4.rows J.recd)
    (hm : f.1.ch = .mat) (hI : I ∈ c) (hy : e ∈ D4.rows I.recd)
    (hrc : f.2.rcv = some e.2.rid) :
    let X := P2cx.backbone x w
    let A := (MatJoint.arm x false f).dropLast
    let B := MatJoint.arm x true e
    let a := (D4.testLeg f.1).length - 1 - 1
    let b := (D4.mainLeg e.1).length - 1
    SC.Hrel.IsArm X f.1.pos A ∧ A.length = a + 1 ∧
    SC.Hrel.IsArm X e.1.pos B ∧ B.length = b + 1 ∧
    SC.Hrel.RelUn X (L.block.Dc+1) f.1.pos A e.1.pos B ∧
    MatJoint.length f.1 ≤ a + ((D4.mainLeg f.1).length - 1) := by
  obtain ⟨_,he,⟨a,b,δ,ha,hb⟩,hun⟩ := matrix_pair hc hJ hf hm hI hy hrc
  have hta := (row_ports hc hI hy δ b hb).2.1
  have htb : D4.undart x δ ∈ SC.Cover.incTags x.P.GS (lastSite x (D4.testLeg f.1)) :=
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hta).2.1,(row_ports hc hJ hf a δ ha).2.2⟩
  have hA := (P7.placement_info L p x w hr hg hc hI hy).2.1
  have hB := (P7.placement_info L p x w hr hg hc hJ hf).2.1
  have hdec := ((of_decide_eq_true (List.mem_filter.mp hc).2).resolve_left
    (List.ne_nil_of_mem hI)).1
  obtain ⟨_,_,A,hA',hmain,_⟩ := matrix_label hdec hI hy he
  have hArm := P2cx.isArm_bare hw hA hA'
  have ha : A ∈ Walks.pfrom x.P.GS (D6.vertex x w e.1.pos) :=
    Walks.mem_pfrom.mpr ⟨hArm.1,hArm.2.1,hArm.2.2.1⟩
  have heq : lastSite x (D4.mainLeg e.1) = A.getLast?.getD x.P.root := by
    rw [hmain,lastSite,List.getLast?_map]
    cases A.getLast? <;> simp [vDec_vEnc]
  have hs : D4.short f.1 = true := by simp [D4.short,hm]
  have hmem : D4.testLeg f.1 ∈ f.1.legs := by
    rcases P1b.testLeg_cases f.1 with ⟨_,_,h,m⟩ | ⟨_,h⟩
    · exact h.symm ▸ m
    rw [h]
    exact main_mem hc hJ hf hs
  obtain ⟨_,s,hsh⟩ := label_data hc hJ hf hs
  obtain ⟨pin,B,hB',htest⟩ := hsh.legs _ hmem
  have hBrm := pin_drop_arm hw hB hB'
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
  refine ⟨hBrm,?_,hArm,?_,?_,?_⟩
  · rw [List.length_dropLast,htest,List.length_map]
    omega
  · have hh := List.length_pos_iff.mpr (Walks.ne_nil_of_head hArm.1)
    rw [hmain,List.length_map]
    omega
  · have hd₁ := G9.incTags_edist htb hta
    rw [heq,hl] at hd₁
    have hdis : x.P.GS.edist (B.dropLast.getLast?.getD x.P.root) (A.getLast?.getD x.P.root) ≤
        ((L.block.Dc+1 : ℕ) : ℕ∞) := by
      have hcB := (MatJoint.leg_props x w hw hB (s := s) (L := D4.testLeg f.1)
        ⟨pin,B,hB',htest⟩).2.1
      change (MatJoint.arm x false f).IsChain x.P.GS.Adj at hcB
      rw [hmb] at hcB
      have hdrop := drop_adj (x := x) hcB hlen
      refine SimpleGraph.edist_triangle.trans ((add_le_add hdrop hd₁).trans ?_)
      exact_mod_cast Nat.add_le_add_right hD 1
    rw [hmain] at hun
    rcases hun with ⟨hlt,h⟩|⟨hlt,h⟩
    · exact Or.inl (genuine_bare hw hlt hA hb ha (earlier_prefix hpref (List.prefix_refl _) h) hdis)
    · rw [SimpleGraph.edist_comm] at hdis
      exact Or.inr (genuine_bare hw hlt hB ha hb (earlier_prefix (List.prefix_refl _) hpref h) hdis)
  · obtain ⟨_,_,_,q,hq,hq'⟩ := row_shape hc hJ hf (by rw [hm]; decide)
    have hh := (MatJoint.layer_overlap hq (hq'.ch.symm.trans hm)).1
    have hcq : MatJoint.common f.1 = MatJoint.common q.1 := by
      exact congrArg (fun Z => MatJoint.common {f.1 with legs := Z}) hq'.legs
    unfold MatJoint.length
    omega

end CritFPTAS.CA1V2J.P16.P16K3.ReqLand
