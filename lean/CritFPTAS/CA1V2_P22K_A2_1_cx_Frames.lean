import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P22K_A2_1_cx_Arrows
import CritFPTAS.CA1V2_P25_alt_agy_RowsZ4Bounds
import CritFPTAS.CA1V2_P7K_S1_1b

/-!
# Recovering contacts from the wired rows
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A2.CX
open Finset AH AH.N ReadoutAsm CA2 SC.Phi ConcreteD SCLevels Walks ConcreteC
open P7K P7K.S1

open private P25.altAgy.RowsZ4Bounds.arms_leg_len_le
  P25.altAgy.RowsZ4Bounds.legEdges_card_le_legsEdgeCount
  from CritFPTAS.CA1V2_P25_alt_agy_RowsZ4Bounds

set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

variable {d : ℕ} {x : Instc d} {w : Word d x.t} {L : Plan d} {p : Par}
  {c : List (Part d x.t)} {I J : Part d x.t} {q y : D4.Inc d}

def Largest (c : List (Part d x.t)) (q : D4.Inc d) :=
  ∀ J ∈ c, ∀ y ∈ D4.rows J.recd, D4.short y.1 = true → y.1.traj ≤ q.1.traj

theorem largest (hI : I ∈ c) (hq : q ∈ D4.rows I.recd) (hs : D4.short q.1 = true) :
    ∃ J ∈ c, ∃ y ∈ D4.rows J.recd, D4.short y.1 = true ∧ Largest c y := by
  classical
  let F := (c.flatMap fun J => D4.rows J.recd).toFinset.filter fun y => D4.short y.1
  have mem {J} (h : J ∈ c) {y} (hy : y ∈ D4.rows J.recd) (ht : D4.short y.1 = true) :
      y ∈ F := mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨J,h,hy⟩),ht⟩
  obtain ⟨y,hy,hle⟩ := exists_max_image F (fun a => a.1.traj) ⟨q,mem hI hq hs⟩
  obtain ⟨hm,ht⟩ := mem_filter.mp hy
  obtain ⟨J,hJ,hj⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hm)
  exact ⟨J,hJ,y,hj,ht,fun _ h _ h' t => hle _ (mem h h' t)⟩

theorem target (hc : c ∈ D8.placements L p x w) (hI : I ∈ c) (hq : q ∈ D4.rows I.recd)
    (hs : D4.short q.1 = true) :
    ∃ J ∈ c, q.1.tgt = some J.recd.base.tmark ∧
      (q.2.out = .wall ↔ J.recd.base.tkind = .wall) ∧
      (if q.1.ch = .mat then
        ∃ y ∈ D4.rows J.recd, q.2.rcv = some y.2.rid ∧
          D4.unshifted L.block x w q.1.pos y.1.pos (D4.testLeg q.1) (D4.mainLeg y.1)
       else D4.scalarTest L x w I.recd J.recd q) := by
  classical
  have hV := (P7.valid_of_placement L p x w hc (List.ne_nil_of_mem hI)).2.2
  obtain ⟨_,_,ht,ha,hf,_,_,_,_,_,hw,_⟩ := hV
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hI
  have hq' := (List.of_mem_zip hq).1
  have hor : q.1.ch = .phys ∨ q.1.ch = .aux ∨ q.1.ch = .mat := by
    cases he : q.1.ch <;> simp [D4.short,he] at hs ⊢
  obtain ⟨a,he⟩ := Option.isSome_iff_exists.mp (ht i (mem_univ _) _ hq' hor)
  have hm : a ∈ (D4.placed c i).base.tgts :=
    List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨_,hq',he⟩)
  obtain ⟨j,hj,hj'⟩ := ha i (mem_univ _) a hm
  rw [← hj'] at he hm
  exact ⟨c.get j,List.get_mem c j,he,hw i (mem_univ _) q hq j hj he,
    hf i (mem_univ _) j hj (.inr hm) q hq he⟩

/-- A pair of matrix ports at the same dart can be recognized by
the receiver id across the whole placement. -/
theorem rid_unique (hc : c ∈ D8.placements L p x w) (hI : I ∈ c)
    (hq : q ∈ D4.rows I.recd) (hJ : J ∈ c) (hy : y ∈ D4.rows J.recd)
    (he : q.2.rid = y.2.rid) : q = y := by
  have hnd := P7.distinct_rids L p x w hc
  exact congrArg Prod.snd (List.inj_on_of_nodup_map hnd
    (List.mem_flatMap.mpr ⟨I,hI,List.mem_map.mpr ⟨q,hq,rfl⟩⟩)
    (List.mem_flatMap.mpr ⟨J,hJ,List.mem_map.mpr ⟨y,hy,rfl⟩⟩) he)

theorem frame_of (hc : c ∈ D8.placements L p x w) (hI : I ∈ c) (hq : q ∈ D4.rows I.recd) :
    ∃ fs : List (D4.Frame d x.t), ∃ F ∈ fs, ∃ q₀ ∈ D4.rows F.recd,
      q ∈ D4.arrows x w (S3w.dsOf L x w fs) (S3w.rsOf fs) q₀ ∧
      (∀ G ∈ fs, ∃ h, G ∈ D4.frames L p x w h) ∧
      (∀ G ∈ fs, ∃ J ∈ c, J.recd.base.tmark = G.recd.base.tmark ∧
        List.Forall₂ S3w.Same (D4.rows G.recd) (D4.rows J.recd)) := by
  classical
  have hdec := ((of_decide_eq_true (List.mem_filter.mp hc).2).resolve_left
    (List.ne_nil_of_mem hI)).1
  obtain ⟨fs,hm,hlen,hpart⟩ := P1b.part_frame hdec
  obtain ⟨a,ha,rfl⟩ := List.getElem_of_mem hI
  have hf : a < fs.length := by omega
  obtain ⟨q₀,hq₀,harr⟩ := S3w.forall₂_mem (hpart a ha hf).2.2 hq
  refine ⟨fs,fs[a],List.getElem_mem hf,q₀,hq₀,harr,?_,?_⟩
  · intro G hG
    obtain ⟨h,_,hh⟩ := S3w.forall₂_mem (S3w.product_map_iff.mp hm) hG
    exact ⟨h,hh⟩
  · intro G hG
    obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem hG
    have hj : k < c.length := by omega
    have hf' := hpart k hj hk
    exact ⟨c[k],List.getElem_mem hj,hf'.1,S3w.forall₂_imp hf'.2.2 (fun _ _ _ _ h => S3w.arrows_same h)⟩


theorem row_shape (hc : c ∈ D8.placements L p x w) (hI : I ∈ c) (hq : q ∈ D4.rows I.recd)
    (ht : q.1.ch ≠ .stop) :
    ∃ wd name s q₀, q₀ ∈ D4.atSlot L x w wd q.1.pos name s ∧ S3w.Same q₀ q := by
  obtain ⟨fs,F,hF,q₀,hq₀,ha,hfs,_⟩ := frame_of hc hI hq
  have hs := S3w.arrows_same ha
  obtain ⟨_,h⟩ := hfs F hF
  rcases Geo.frame_row_shape x w h hq₀ with ⟨h₀,_⟩ | ⟨wd,name,s,hu,_⟩
  · exact (ht (hs.ch.trans h₀)).elim
  exact ⟨wd,name,s,q₀,by rw [hs.pos]; exact hu,hs⟩

theorem label_data (hc : c ∈ D8.placements L p x w) (hI : I ∈ c) (hq : q ∈ D4.rows I.recd)
    (hs : D4.short q.1 = true) :
    G9.ShortSpec x q.1 ∧ ∃ s, Geo.LegShape x w q.1.pos s q.1 := by
  obtain ⟨wd,name,s,q₀,h₀,he⟩ := row_shape hc hI hq (by intro e; simp [D4.short,e] at hs)
  have h₁ : D4.short q₀.1 = true := by unfold D4.short at hs ⊢; rwa [he.ch] at hs
  exact ⟨G9.ShortSpec.of_same he (G9.atSlot_spec h₀ h₁),s,
    Geo.LegShape.of_eq x w (Geo.atSlot_shape x w h₀).1 he.legs he.matIO he.ch⟩

theorem leg_bound {s : Fin d} {pin : Bool} {A : List x.V}
    (hc : c ∈ D8.placements L p x w) (hI : I ∈ c) (hq : q ∈ D4.rows I.recd)
    (ha : A ∈ D4.arms x w q.1.pos s pin) (hm : A.map vEnc ∈ q.1.legs) :
    A.length ≤ q.1.traj + 3 := by
  have hw := (P7.valid_of_placement L p x w hc (List.ne_nil_of_mem hI)).1 I hI
  have he := hw.1.2.2.2.1 q.1 (List.of_mem_zip hq).1
  have hl := P25.altAgy.RowsZ4Bounds.arms_leg_len_le x w _ _ _ ha
  rw [List.length_map] at hl
  exact hl.trans (Nat.add_le_add_right
    ((P25.altAgy.RowsZ4Bounds.legEdges_card_le_legsEdgeCount hm).trans he.ge) _)

theorem paid_leg {l : List ℕ} {t : ℕ} (hc : c ∈ D8.placements L p x w)
    (hI : I ∈ c) (hq : q ∈ D4.rows I.recd) (hs : D4.short q.1 = true)
    (hm : l ∈ q.1.legs) (ht : q.1.traj ≤ t) : FaceLeg x w q.1.pos t l := by
  obtain ⟨_,s,ha⟩ := label_data hc hI hq hs
  obtain ⟨pin,A,hA,rfl⟩ := ha.legs _ hm
  have hl := leg_bound hc hI hq hA hm
  obtain ⟨z,rest,_,he⟩ := D1.arms_start x w hA
  exact Or.inr ⟨A,s,pin,A.length,hA,by rw [he]; simp,by simp,by omega⟩

theorem matrix_ports (hc : c ∈ D8.placements L p x w) (hI : I ∈ c)
    (hq : q ∈ D4.rows I.recd) (hm : q.1.ch = .mat)
    (hJ : J ∈ c) (hy : y ∈ D4.rows J.recd) (hr : q.2.rcv = some y.2.rid) :
    ∃ a b e, q.1.matIO = some (a,e) ∧ y.1.matIO = some (e,b) := by
  obtain ⟨fs,F,_,q₀,_,ha,_,hpart⟩ := frame_of hc hI hq
  have hs := S3w.arrows_same ha
  have hm₀ := hs.ch.symm.trans hm
  rcases S3w.arrows_cases ha with ⟨_,y₀,hy₀,a,e,b,h₀,h₁,_,he⟩ | ⟨hd,_⟩ | ⟨hn,_⟩
  · obtain ⟨G,hG,hyG⟩ := List.mem_flatMap.mp hy₀
    obtain ⟨P,hP,_,hsame⟩ := hpart G hG
    obtain ⟨u,hu,hsu⟩ := S3w.forall₂_mem_left hsame hyG
    have heq : y = u := rid_unique hc hJ hy hP hu (by
      rw [he] at hr
      rw [hsu.rid]
      exact Option.some.inj hr.symm)
    exact ⟨a,b,e,hs.matIO.trans h₀,heq.symm ▸ hsu.matIO.trans h₁⟩
  · simp [D4.demand,hm₀] at hd
  · exact (hn hm₀).elim


def ports (x : Instc d) (r : RowD) : Prop :=
  ∀ a e, r.matIO = some (a,e) → r.ch = .mat ∧
    D4.undart x a ∈ SC.Cover.incTags x.P.GS (lastSite x (D4.mainLeg r)) ∧
    ((D4.undart x e).1 = lastSite x (D4.testLeg r) ∨
      (D4.undart x e).2 = lastSite x (D4.testLeg r))

theorem outputs_ports {i : ℕ} {s : Fin d} {r : RowD} (h : r ∈ D4.outputs x w i s) :
    ports x r := by
  obtain ⟨A,hA,ha⟩ := List.mem_flatMap.mp h
  have last (P : List x.V) : lastSite x (P.map vEnc) = P.getLast?.getD x.P.root := by
    unfold lastSite
    rw [List.getLast?_map]
    cases P.getLast? <;> simp [vDec_vEnc]
  rcases List.mem_cons.mp ha with rfl|ha
  · intro a e he; cases he
  obtain ⟨o,ho,hu⟩ := List.mem_flatMap.mp ha
  rcases List.mem_cons.mp hu with rfl|hu
  · intro a e he; cases he
  obtain ⟨⟨b,test⟩,hb,hr⟩ := List.mem_filterMap.mp hu
  dsimp only at hr
  split at hr
  · cases hr
  cases hr
  intro a e he
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj he.symm)
  refine ⟨rfl,?_,?_⟩
  · change D4.undart x (D4.dart o) ∈ SC.Cover.incTags x.P.GS (lastSite x (A.map vEnc))
    rw [D1.undart_dart,last]
    exact mem_toList.mp ho
  · change (D4.undart x (D4.dart b)).1 =
        lastSite x ((A.map vEnc :: test)[1]?.getD (A.map vEnc)) ∨
      (D4.undart x (D4.dart b)).2 = lastSite x ((A.map vEnc :: test)[1]?.getD (A.map vEnc))
    rw [D1.undart_dart]
    rcases List.mem_append.mp hb with hb|hb
    · obtain ⟨b',hb',he⟩ := List.mem_map.mp hb
      cases he
      simp only [List.getElem?_cons_succ,List.getElem?_nil,Option.getD_none,last]
      exact (mem_filter.mp (mem_toList.mp hb')).2.2
    · obtain ⟨B,_,he⟩ := List.mem_filterMap.mp hb
      split at he
      · rename_i v u rest hrev
        split at he
        · contradiction
        cases he
        left
        change v = lastSite x (B.map vEnc)
        rw [last,← List.head?_reverse,hrev]; rfl
      · contradiction

theorem row_ports (hc : c ∈ D8.placements L p x w) (hI : I ∈ c) (hq : q ∈ D4.rows I.recd) :
    ports x q.1 := by
  obtain ⟨fs,F,hF,q₀,hq₀,ha,hfs,_⟩ := frame_of hc hI hq
  have hs := S3w.arrows_same ha
  obtain ⟨_,h⟩ := hfs F hF
  rcases Geo.frame_row_shape x w h hq₀ with ⟨_,_,hm,_⟩|⟨wd,name,s,h₀,_⟩
  · intro a e he
    rw [hs.matIO,hm] at he
    contradiction
  obtain ⟨ℓ,hℓ,t,ht,hq₀'⟩ := mem_atSlot h₀
  obtain ⟨v,hv,hu⟩ := List.mem_flatMap.mp ht
  obtain ⟨a,rfl,_⟩ := mem_alternatives hv
  obtain ⟨_,hch,_,_,_,hmio,hlegs,_⟩ := er_fields (er_of_mem_terms hu)
  have hh : ports x ℓ := by
    rcases List.mem_cons.mp hℓ with rfl|hℓ
    · intro a e he; cases he
    exact outputs_ports hℓ
  unfold ports D4.testLeg D4.mainLeg at hh ⊢
  rw [hs.matIO,hs.ch,hs.legs,hq₀']
  simp only [D4.annotate]
  rw [hch,hmio,hlegs]
  exact hh

theorem main_mem (hc : c ∈ D8.placements L p x w) (hI : I ∈ c) (hq : q ∈ D4.rows I.recd)
    (hs : D4.short q.1 = true) : D4.mainLeg q.1 ∈ q.1.legs := by
  have hlen := (label_data hc hI hq hs).1.1
  unfold D4.mainLeg
  cases h : q.1.legs with
  | nil => simp [h] at hlen
  | cons => simp

theorem matrix_contact (hc : c ∈ D8.placements L p x w) (hI : I ∈ c)
    (hq : q ∈ D4.rows I.recd) (hm : q.1.ch = .mat) (hmax : Largest c q) (hrec : c ∈ recorded L p x w)
    (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g) : Contact L.block x w q.1 := by
  have hs : D4.short q.1 = true := by simp [D4.short,hm]
  obtain ⟨J,hJ,_,_,h⟩ := target hc hI hq hs
  rw [if_pos hm] at h
  obtain ⟨y,hy,hr,hu⟩ := h
  obtain ⟨a,b,e,ha,hb⟩ := matrix_ports hc hI hq hm hJ hy hr
  have he := (row_ports hc hI hq a e ha).2.2
  obtain ⟨hmat,hy',_⟩ := row_ports hc hJ hy e b hb
  have ht : D4.short y.1 = true := by simp [D4.short,hmat]
  have hpos := Dictionary.row_pos L p x w hR hg c hrec J hJ y hy
  have hleg : D4.testLeg q.1 ∈ q.1.legs := by
    rcases P1b.testLeg_cases q.1 with ⟨t,_,h,m⟩|⟨_,h⟩
    · exact h.symm ▸ m
    rw [h]; exact main_mem hc hI hq hs
  refine Or.inl ⟨_,_,_,hpos,paid_leg hc hI hq hs hleg le_rfl,
    paid_leg hc hJ hy ht (main_mem hc hJ hy ht) (hmax J hJ y hy ht),hu,?_⟩
  have hmem : D4.undart x e ∈ SC.Cover.incTags x.P.GS (lastSite x (D4.testLeg q.1)) :=
    mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy').2.1,he⟩
  exact (G9.incTags_edist hmem hy').trans (by simp)

end CritFPTAS.CA1V2J.P22.K.A2.CX
end
