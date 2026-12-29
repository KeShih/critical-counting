import CritFPTAS.CA1V2_P16K3_ArrowMatrixContact
import CritFPTAS.CA1V2_P22K_A2_1_cx_Landing

/-! # Scalar contacts for optional records

The selected tag lands either at a known offset within the incoming
stretch or on a particular prefix of one of the two terminal legs.
The distance budget here leaves one step for dropping a final pin.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arrow
open Finset Function AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open Predict P16K P16K.P2cx P7K P7K.S1 P7K.S2w P22.K.A2.CX ConcreteC
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d : ℕ} {x : Instc d} {w : Word d x.t} {L : Plan d} {p : Par}
  {c : List (Part d x.t)} {I J : Part d x.t} {q y : D4.Inc d}
  {f : D4.Face x.V} {a : Key x.V} {u v : CanonPart d x.t}

private theorem Context.face_main_last (hc : Context L p x w c) (hI : I ∈ c)
    (hq : q ∈ D4.rows I.recd) (hs : D4.short q.1 = true) :
    ∃ n, q.1.site = some n ∧ lastSite x (D4.mainLeg q.1) = vDec x.P n := by
  obtain ⟨hsp,s,hl⟩ := hc.label_data hI hq hs
  obtain ⟨pin,A,hA,he⟩ := hl.legs _ (hc.main_mem hI hq hs)
  obtain ⟨z,rest,_,ha⟩ := D1.arms_start x w hA
  have hne : A ≠ [] := by rw [ha]; simp
  rw [hsp.2.1,he,List.getLast?_map,List.getLast?_eq_some_getLast hne,last_encode]
  exact ⟨_,rfl,by simp [List.getLast?_eq_some_getLast hne,vDec_vEnc]⟩

private theorem Context.face_tagged (hc : Context L p x w c) (hI : I ∈ c)
    (hq : q ∈ D4.rows I.recd) (hs : D4.short q.1 = true)
    (ht : D4.tagOf x q.1 = some a) :
    AtSite x a (lastSite x (D4.mainLeg q.1)) := by
  obtain ⟨n,hn,hz⟩ := hc.face_main_last hI hq hs
  rw [hz]
  by_cases h : q.1.ch = .aux
  · obtain ⟨e,he,hm⟩ := (hc.label_data hI hq hs).1.2.2.1 h
    rw [hn] at hm
    refine .inr ⟨D4.undart x e,?_,hm⟩
    simpa [D4.tagOf,h,he] using ht.symm
  have hp : q.1.ch = .phys := by
    cases he : q.1.ch <;> first | contradiction | rfl | simp [D4.tagOf,he] at ht
  exact .inl (by simpa [D4.tagOf,hp,hn] using ht.symm)

private theorem Context.face_row_hit (hc : Context L p x w c) (hJ : J ∈ c)
    (hy : y ∈ D4.rows J.recd) {z : x.V} (ha : AtSite x a z)
    (hf : f ∈ D4.rowFaces L x w y) (ht : a ∈ f.tags)
    (hD : 1 ≤ L.block.Dc) :
    f.base = y.1.pos ∧ f.shifted = false ∧
      x.P.GS.edist z (lastSite x f.path) ≤ (L.block.Dc : ℕ∞) ∧
      (y.1.ch = .fore ∧ f.path = [vEnc (D6.vertex x w y.1.pos)] ∨
       f.path ≠ [] ∧ ∃ l ∈ y.1.legs, f.path <+: l) := by
  have h1 : (1 : ℕ∞) ≤ (L.block.Dc : ℕ∞) := by exact_mod_cast hD
  by_cases hfore : y.1.ch = .fore
  · simp only [D4.rowFaces,hfore,List.mem_singleton] at hf
    subst f
    refine ⟨rfl,rfl,le_trans ?_ h1,.inl ⟨hfore,rfl⟩⟩
    simpa [lastSite] using ha.ball (k := 1)
      (u := (some (vEnc (D6.vertex x w y.1.pos)) |>.map (vDec x.P) |>.getD
        (D6.vertex x w y.1.pos))) ht
  have hs : D4.short y.1 = true := by
    cases he : y.1.ch <;> first | contradiction | solve | simp [D4.short,he] | simp [D4.rowFaces,he] at hf
  have hh : f ∈ (y.1.legs.flatMap fun path =>
        (List.range' 1 path.length).map fun k =>
          ⟨D4.physicalSet (SC.Cover.declBalls x.P.GS (L.block.Dc - 1)
            [((path.take k).getLast?.map (vDec x.P)).getD (D6.vertex x w y.1.pos)]),
           y.1.pos, false, false, some y.2.rid, path.take k⟩) ++
      ((match y.1.ch with
        | .mat => y.1.matIO.map fun io : ℕ × ℕ => D4.phase (D4.undart x io.1)
        | _ => D4.tagOf x y.1).map fun b =>
          (⟨{b},y.1.pos,false,false,some y.2.rid,
            y.1.legs.head?.getD [vEnc (D6.vertex x w y.1.pos)]⟩ : D4.Face x.V)).toList := by
    unfold D4.rowFaces at hf
    cases he : y.1.ch <;> simp only [D4.short,he] at hs
    all_goals first | contradiction | (simp only [he] at hf ⊢; exact hf)
  rcases List.mem_append.mp hh with hp|ho
  · obtain ⟨l,hl,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hp
    obtain ⟨hk1,hk2⟩ := List.mem_range'_1.mp hk
    have hne : l.take k ≠ [] := by
      intro hn
      have hh := congrArg List.length hn
      rw [List.length_take,List.length_nil] at hh
      omega
    have he := ha.ball (k := L.block.Dc-1)
      (u := ((l.take k).getLast?.map (vDec x.P)).getD (D6.vertex x w y.1.pos)) ht
    rw [endpoint_value _ hne] at he
    exact ⟨rfl,rfl,he.trans (ENat.natCast_le_natCast.mpr (by omega)),
      .inr ⟨hne,l,hl,List.take_prefix k l⟩⟩
  obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp (Option.mem_toList.mp ho)
  have he : y.1.legs.head?.getD [vEnc (D6.vertex x w y.1.pos)] = D4.mainLeg y.1 := by
    have hl := hc.main_mem hJ hy hs
    unfold D4.mainLeg
    cases h : y.1.legs with
    | nil => simp [h] at hl
    | cons => rfl
  have hab : a = b := mem_singleton.mp ht
  subst b
  dsimp only
  rw [he]
  have hne : D4.mainLeg y.1 ≠ [] := by
    obtain ⟨_,hn,-⟩ := hc.face_main_last hJ hy hs
    have he := (hc.label_data hJ hy hs).1.2.1
    rw [hn] at he
    intro hnil
    simp [hnil] at he
  refine ⟨rfl,rfl,le_trans (ha.near ?_) h1,
    .inr ⟨hne,_,hc.main_mem hJ hy hs,List.prefix_refl _⟩⟩
  by_cases hmat : y.1.ch = .mat
  · rw [hmat] at hb
    obtain ⟨⟨u,v⟩,hu,rfl⟩ := Option.map_eq_some_iff.mp hb
    exact .inr ⟨_,rfl,(hc.row_ports hJ hy u v hu).2.1⟩
  refine hc.face_tagged hJ hy hs ?_
  cases e : y.1.ch <;> first | contradiction | (rw [e] at hb; exact hb)

private theorem Context.face_test (hc : Context L p x w c)
    (hI : I ∈ c) (hq : q ∈ D4.rows I.recd) (hd : D4.demand q.1 = true)
    (hJ : J ∈ c) (he : q.1.tgt = some J.recd.base.tmark) :
    D4.scalarTest L x w I.recd J.recd q := by
  have hn : q.1.ch ≠ .mat := by intro hm; simp [D4.demand,hm] at hd
  have hV := hc.valid (List.ne_nil_of_mem hI)
  obtain ⟨_,_,_,_,hf,_⟩ := hV
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hI
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hJ
  have hm : (D4.placed c j).base.tmark ∈ (D4.placed c i).base.tgts :=
    List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,(List.of_mem_zip hq).1,he⟩)
  have h := hf i (mem_univ _) j (mem_univ _) (.inr hm) q hq he
  rw [if_neg hn] at h
  exact h

private theorem face_decls {D : D4.Declaration x.V} {R : IRec d}
    (hm : D ∈ wireDecls L x w R.tmark R.strPiv.head? (unw y)) :
    D.wall = false ∧ ((D.str = false ∧ D.faces = D4.rowFaces L x w y) ∨
    D.str = true ∧ ∃ i, R.Gst = R.tmark - i ∧
      D.faces = D4.stretchFaces L x w (some (R.tmark * (d+5))) i R.tmark) := by
  cases hr : R.strPiv with
  | nil =>
    rw [hr] at hm
    obtain rfl := List.mem_singleton.mp hm
    exact ⟨rfl,.inl ⟨rfl,rfl⟩⟩
  | cons i rest =>
    rw [hr] at hm
    rcases List.mem_cons.mp hm with rfl|hm
    · exact ⟨rfl,.inr ⟨rfl,i,by rw [IRec.Gst,hr],rfl⟩⟩
    obtain rfl := List.mem_singleton.mp hm
    exact ⟨rfl,.inl ⟨rfl,rfl⟩⟩

theorem Context.scalar_face (hc : Context L p x w c)
    (hD : 1 ≤ L.block.Dc) (ho : isOpt L p x c)
    (hu : u ∈ records L p c) (hv : v ∈ records L p c) (hp : Parent u v)
    (hq : Terminal u.core.recd q) (hy : Terminal v.core.recd y)
    (hj : y.1.pos ≤ x.t) (hd : D4.demand q.1) :
    (∃ k, k ≤ y.1.pos ∧ y.1.pos - k ≤ v.core.recd.base.Gst ∧
      D4.shifted x w q.1.pos (D4.mainLeg q.1) k ∧
      Side x w L.block.Dc k (lastSite x (D4.mainLeg q.1))) ∨
    (∃ B, D4.unshifted L.block x w q.1.pos y.1.pos (D4.mainLeg q.1) B ∧
      x.P.GS.edist (lastSite x (D4.mainLeg q.1)) (lastSite x B) ≤ (L.block.Dc : ℕ∞) ∧
      (y.1.ch = .fore ∧ B = [vEnc (D6.vertex x w y.1.pos)] ∨
       B ≠ [] ∧ ∃ l ∈ y.1.legs, B <+: l)) := by
  have hm := hc.wire_menu ho hu hv hp hq hy
  have htgt := (hc.address ho hu hp hq).1
  have hnf : q.1.ch ≠ .fore := by intro he; simp [D4.demand,he] at hd
  have hnm : (unw q).1.ch ≠ .mat := by
    change q.1.ch ≠ .mat
    intro he; simp [D4.demand,he] at hd
  rw [if_neg hnf] at htgt
  rw [wireMenu,if_neg hnm,List.mem_toFinset] at hm
  rcases S3w.arrows_cases hm with ⟨hm,-⟩|⟨-,a,D,f,n,hta,hmem,-,hfind,he⟩|⟨-,hn,-⟩
  · exact (hnm hm).elim
  case inr.inr => exact (Bool.noConfusion (hd.symm.trans hn))
  change D4.tagOf x q.1 = some a at hta
  have htag : a ∈ f.tags := by simpa using List.find?_some hfind
  have hwit : q.1.wit = some (Nat.pair (D4.baseAt x w a f) n) :=
    congrArg (fun z : D4.Inc d => z.1.wit) he
  have hout : q.2.out = (if D.wall then OutK.wall else if D.str then .dstr D.owner
      else .dset D.owner) := congrArg (fun z : D4.Inc d => z.2.out) he
  obtain ⟨I,hI,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  change Terminal I.recd q at hq
  change Terminal J.recd y at hy
  have hypos := (hc.terminal_shape ho hJ hy).1
  obtain ⟨k,n',hk,test⟩ := hc.face_test hI hq.1 hd hJ htgt
  obtain ⟨rfl,rfl⟩ := Nat.pair_eq_pair.mp (Option.some.inj (hwit.symm.trans hk))
  have hs : D4.short q.1 = true := by
    rcases S3w.demand_iff.mp hd with h|h <;> simp [D4.short,h]
  have ha := hc.face_tagged hI hq.1 hs hta
  obtain ⟨hwall,hcase⟩ := face_decls (L := L) (x := x) (w := w) (R := J.recd.base)
    (y := y) hmem
  rw [hout,if_neg (by simp [hwall])] at test
  rcases hcase with ⟨hstr,hfaces⟩|⟨hstr,i,hG,hfaces⟩
  · rw [if_neg (by simp [hstr])] at test
    obtain ⟨b,hb,hb'⟩ := test
    have hfn : D.faces[n]? = some f :=
      List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some hfind)
    rw [hfaces] at hfn
    rw [hc.opt_faces ho hJ hy,rowFaces_unw] at hb
    have hbf := Option.some.inj (hb.symm.trans hfn)
    subst b
    obtain ⟨hb,hs,he,hcase⟩ := hc.face_row_hit hJ hy.1 ha (List.mem_of_getElem? hfn) htag hD
    rw [if_neg (by simp [hs]),hb] at hb'
    exact .inr ⟨f.path,hb'.1,he,hcase⟩
  rw [if_pos hstr] at test
  rw [hfaces] at hfind
  rw [hypos] at hj
  obtain ⟨-,hphys,hside⟩ := side_stretch hj hfind
  obtain ⟨hstar,hlo,hhi,-⟩ := C1c.stretchFaces_mem
    (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some hfind)))
  have hk0 : D4.baseAt x w a f = f.base := C1c.baseAt_nonstar a hstar
  refine .inl ⟨D4.baseAt x w a f,by rwa [hk0,hypos],?_,test,?_⟩
  · change _ ≤ J.recd.base.Gst
    rw [hk0,hG,hypos]
    exact Nat.sub_le_sub_left hlo _
  rw [ha.eq hphys]
  exact hside

open P16K2Skeptic.DartCX
variable {i j : ℕ} {A B : List x.V}

private theorem scalar_genuine (hw : (x.P.bareRun w).isSome)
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

private theorem scalar_initial (ha : SC.Hrel.IsArm (P2cx.backbone x w) j B)
    {k : ℕ} (hk : 1 ≤ k) :
    B.take k ∈ Walks.pfrom x.P.GS (D6.vertex x w j) := by
  refine Walks.mem_pfrom.mpr ⟨?_,ha.2.1.take,ha.2.2.1.take k⟩
  rw [List.head?_take,if_neg (by omega)]
  exact ha.1

private theorem scalar_shift {k : ℕ} (hi : i ≤ x.t) (hk : k ≤ x.t)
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

private theorem scalar_main {s : Fin d} {F : List ℕ}
    (hw : (x.P.bareRun w).isSome) (hi : i ≤ x.t) (hj : j ≤ x.t)
    (hA : SC.Hrel.IsArm (P2cx.backbone x w) i A)
    (hB : B ∈ D4.arms x w j s false)
    (hU : D4.unshifted L.block x w i j (A.map vEnc) F)
    (hd : x.P.GS.edist (lastSite x (A.map vEnc)) (lastSite x F) ≤ (L.block.Dc : ℕ∞))
    (hne : F ≠ []) (hp : F <+: B.map vEnc) :
    ∃ n, n ≤ B.length - 1 ∧
      SC.Hrel.RelUn (P2cx.backbone x w) (L.block.Dc+1) i A j (B.take (n+1)) := by
  have hlen := hp.length_le
  rw [List.length_map] at hlen
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero ((List.length_pos_iff.mpr hne).ne')
  have he : F = (B.take (n+1)).map vEnc := by
    have he := List.prefix_iff_eq_take.mp hp
    rwa [hn,← List.map_take] at he
  refine ⟨n,by omega,scalar_genuine hw hi hj hA
    (scalar_initial (P2cx.isArm_bare hw hj hB) (by omega)) ?_ hU hd ?_⟩
  · rw [he]
  · rw [he,last_encode,SimpleGraph.edist_self]
    simp

private theorem scalar_test {s : Fin d} {F : List ℕ}
    (hw : (x.P.bareRun w).isSome) (hi : i ≤ x.t) (hj : j ≤ x.t)
    (hA : SC.Hrel.IsArm (P2cx.backbone x w) i A)
    (hB : B ∈ D4.arms x w j s true)
    (hU : D4.unshifted L.block x w i j (A.map vEnc) F)
    (hd : x.P.GS.edist (lastSite x (A.map vEnc)) (lastSite x F) ≤ (L.block.Dc : ℕ∞))
    (hne : F ≠ []) (hp : F <+: B.map vEnc) :
    ∃ n, n ≤ B.length - 1 - 1 ∧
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
  · have hb := scalar_initial hBrm (show 1 ≤ n+1 by omega)
    rw [List.dropLast_eq_take,List.take_take,min_eq_left (by omega)] at hb
    refine ⟨n,by omega,scalar_genuine hw hi hj hA hb ?_ hU hd ?_⟩
    · rw [he]
    · rw [he,last_encode,SimpleGraph.edist_self]
      simp
  rw [List.take_of_length_le (by omega)] at he
  have hb : B.dropLast ∈ Walks.pfrom x.P.GS (D6.vertex x w j) :=
    Walks.mem_pfrom.mpr ⟨hBrm.1,hBrm.2.1,hBrm.2.2.1⟩
  refine ⟨B.length-1-1,le_rfl,?_⟩
  rw [show B.length-1-1+1 = B.length-1 by omega,← List.dropLast_eq_take]
  refine scalar_genuine hw hi hj hA hb ?_ hU hd ?_
  · rw [he,List.dropLast_eq_take]
    exact (List.take_prefix _ _).map _
  · rw [he,last_encode]
    have hleg := MatJoint.leg_props x w hw hj (s := s) (L := B.map vEnc) ⟨true,B,hB,rfl⟩
    have hb' : MatJoint.decode x (B.map vEnc) = B := by
      simp [MatJoint.decode,List.map_map,comp_def,vDec_vEnc]
    rw [hb'] at hleg
    exact drop_adj (x := x) hleg.2.1 hpos

theorem Context.scalar_label_drop (hc : Context L p x w c)
    (hw : (x.P.bareRun w).isSome) (hD : 1 ≤ L.block.Dc) (ho : isOpt L p x c)
    (hu : u ∈ records L p c) (hv : v ∈ records L p c) (hp : Parent u v)
    {l l' : WireLabel d x.t} (hl : Labels u l) (hl' : Labels v l') (hdm : D4.demand l.2.2.1) :
    let X := P2cx.backbone x w
    let A := MatJoint.arm x true l.2.2
    (∃ n, n ≤ (D4.mainLeg l'.2.2.1).length - 1 ∧
      SC.Hrel.RelUn X (L.block.Dc+1) l.1.val A l'.1.val
        (if l'.2.2.1.ch = .fore then [SCB25.bareVtx x.P w l'.1.val] else
          (MatJoint.arm x true l'.2.2).take (n+1))) ∨
    (∃ n, l'.2.2.1.ch = .mat ∧ n ≤ (D4.testLeg l'.2.2.1).length - 1 - 1 ∧
      SC.Hrel.RelUn X (L.block.Dc+1) l.1.val A l'.1.val
        ((MatJoint.arm x false l'.2.2).take (n+1))) ∨
    (∃ b, b ≤ v.core.recd.base.Gst ∧ b ≤ l'.1.val ∧
      SC.Hrel.G3Sh X (L.block.Dc+1) l.1.val (l'.1.val - b) A) := by
  obtain ⟨I,hI,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  obtain ⟨J,hJ,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hv)
  obtain ⟨q,hq⟩ := (hc.unique_terminal ho hI).exists
  obtain ⟨y,hy⟩ := (hc.unique_terminal ho hJ).exists
  have hpi : q.1.pos = l.1.val := (hc.terminal_shape ho hI hq).1.trans hl.1
  have hpj : y.1.pos = l'.1.val := (hc.terminal_shape ho hJ hy).1.trans hl'.1
  have hi : q.1.pos ≤ x.t := hpi.symm ▸ l.1.isLt.le
  have hj : y.1.pos ≤ x.t := hpj.symm ▸ l'.1.isLt.le
  rw [← hl.2.2 q hq] at hdm
  change D4.demand q.1 = true at hdm
  rw [← hl.2.2 q hq,← hl'.2.2 y hy,← hpi,← hpj]
  dsimp only
  have hslot := hc.unw_atSlot ho hu hq
  obtain ⟨A,hA,hleg,-,-,-,hpos,-⟩ := C1c.atSlot_demand hslot hdm
  change q.1.legs = [A.map vEnc] at hleg
  change q.1.pos = _ at hpos
  rw [← hpos] at hA
  have hArm := P2cx.isArm_bare hw hi hA
  have hea : D4.mainLeg q.1 = A.map vEnc := by simp [D4.mainLeg,hleg]
  have hma : MatJoint.arm x true (unw q) = A := by
    change (D4.mainLeg q.1).map (vDec x.P) = A
    rw [hea]
    simp [List.map_map,comp_def,vDec_vEnc]
  rw [hma]
  rcases hc.scalar_face hD ho hu hv hp hq hy hj hdm with
      ⟨k,hk,hG,hsh,hside⟩|⟨F,hU,hd,hface⟩
  · refine .inr (.inr ⟨y.1.pos-k,hG,Nat.sub_le _ _,?_⟩)
    rw [hea] at hsh hside
    rw [Nat.sub_sub_self hk]
    exact scalar_shift hi (hk.trans hj) hArm hsh hside
  rw [hea] at hU hd
  rcases hface with ⟨hfore,rfl⟩|⟨hne,f,hf,hpF⟩
  · refine .inl ⟨0,Nat.zero_le _,?_⟩
    rw [if_pos (show (unw y).1.ch = .fore from hfore)]
    have hb : [D6.vertex x w y.1.pos] ∈ Walks.pfrom x.P.GS (D6.vertex x w y.1.pos) :=
      Walks.mem_pfrom.mpr ⟨rfl,by simp,List.isChain_singleton _⟩
    exact scalar_genuine hw hi hj hArm hb (List.prefix_refl _) hU hd
      (by simp [lastSite,vDec_vEnc])
  obtain ⟨hpos',-,-,hf'⟩ := hc.terminal_shape ho hJ hy
  rw [← hpos'] at hf'
  rcases hf' with ⟨-,hlg⟩|⟨B,hB,hcases⟩
  · simp [hlg] at hf
  have hm : D4.mainLeg y.1 = B.map vEnc := by
    rcases hcases with ⟨-,hlg⟩|⟨-,hlg|⟨_,_,hlg,-⟩⟩ <;> simp [D4.mainLeg,hlg]
  have hnf : (unw y).1.ch ≠ .fore := by
    change y.1.ch ≠ .fore
    rcases hcases with ⟨h|h,-⟩|⟨h,-⟩ <;> rw [h] <;> decide
  have hmb : MatJoint.arm x true (unw y) = B := by
    change (D4.mainLeg y.1).map (vDec x.P) = B
    rw [hm]
    simp [List.map_map,comp_def,vDec_vEnc]
  by_cases he : f = B.map vEnc
  · rw [he] at hpF
    obtain ⟨n,hn,h⟩ := scalar_main hw hi hj hArm hB hU hd hne hpF
    refine .inl ⟨n,?_,?_⟩
    · change n ≤ (D4.mainLeg y.1).length - 1
      rwa [hm,List.length_map]
    rw [if_neg hnf,hmb]
    exact h
  rcases hcases with ⟨-,hlg⟩|⟨hmat,hlg|⟨C,hC,hlg,-⟩⟩
  · simp [hlg,he] at hf
  · simp [hlg,he] at hf
  rw [hlg] at hf
  have he' : f = C.map vEnc := List.mem_singleton.mp ((List.mem_cons.mp hf).resolve_left he)
  have ht : D4.testLeg y.1 = C.map vEnc := by simp [D4.testLeg,hlg]
  have hmc : MatJoint.arm x false (unw y) = C := by
    change (D4.testLeg y.1).map (vDec x.P) = C
    rw [ht]
    simp [List.map_map,comp_def,vDec_vEnc]
  rw [he'] at hpF
  obtain ⟨n,hn,h⟩ := scalar_test hw hi hj hArm hC hU hd hne hpF
  refine .inr (.inl ⟨n,hmat,?_,?_⟩)
  · change n ≤ (D4.testLeg y.1).length - 1 - 1
    rwa [ht,List.length_map]
  rw [hmc]
  exact h

end CritFPTAS.CA1V2J.P16.P16K3.Arrow
end
