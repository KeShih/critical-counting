import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P22K_A2_1_cx_Arrows
import CritFPTAS.CA1V2_P7K_S1_1c

/-!
# Shifted contacts in stretch and star declarations

The first scan of a stretch takes precedence over every side face.
In particular the next backbone site in a one-step stretch cannot
be selected with the preceding pivot as its base.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A2.CX
open Finset AH AH.N ReadoutAsm CA2 SC.Phi ConcreteD SCLevels Walks
open SC.Hrel ConcreteC P7K.S1

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

variable {d : ℕ} {x : Instc d} {w : Word d x.t} {i j k D n : ℕ} {L : Plan d}
  {f : D4.Face x.V} {a : Key x.V} {rcv : Option ℕ}

def Side (x : Instc d) (w : Word d x.t) (D k : ℕ) (z : x.V) : Prop :=
  ∃ O, IsOffshoot (geom x w) D k O ∧ z ∈ O

theorem side_pivot (x : Instc d) (w : Word d x.t) (D k : ℕ) :
    Side x w D k (D6.vertex x w k) :=
  ⟨[_],⟨rfl,by simp,List.isChain_singleton _,by simp,by simp,by simp⟩,List.mem_singleton_self _⟩

theorem side_walk {z : x.V} (p : x.P.GS.Walk (D6.vertex x w k) z)
    (hp : p.IsPath) (hl : p.length ≤ D)
    (he : 0 < p.length → p.getVert 1 ≠ D6.vertex x w (k+1) ∧
      (k = 0 ∨ p.getVert 1 ≠ D6.vertex x w (k-1))) :
    Side x w D k z := by
  have hi (v : x.V) (hv : p.support[1]? = some v) : 0 < p.length ∧ p.getVert 1 = v := by
    have h : 1 < p.support.length := List.getElem?_eq_some_iff.mp hv |>.choose
    rw [p.length_support] at h
    exact ⟨by omega,Option.some.inj ((p.getVert_eq_support_getElem? (by omega)).trans hv)⟩
  refine ⟨p.support,⟨?_,hp.support_nodup,p.isChain_adj_support,?_,?_,?_⟩,p.end_mem_support⟩
  · cases p <;> rfl
  · rw [p.length_support]; omega
  · intro _ h
    exact (he (hi _ h).1).1 (hi _ h).2
  · intro hk h
    exact ((he (hi _ h).1).2.resolve_left (by omega)) (hi _ h).2

theorem first_scan {α : Type} (u v : List α) (test : α → Bool) {f : α}
    (h : (u ++ v).zipIdx.find? (fun t => test t.1) = some (f,n)) :
    f ∈ u ∨ (f ∈ v ∧ ∀ b ∈ u, test b ≠ true) := by
  rw [List.zipIdx_append,List.find?_append] at h
  cases he : u.zipIdx.find? (fun t => test t.1) with
  | none =>
    rw [he,Option.none_or] at h
    have hmem := List.mem_of_find?_eq_some h
    refine .inr ⟨?_,?_⟩
    · rw [(List.mem_zipIdx hmem).2.2]
      exact List.getElem_mem _
    · intro b hb
      obtain ⟨m,hm⟩ := List.mem_iff_getElem?.mp hb
      exact List.find?_eq_none.mp he (b,m) (List.mem_zipIdx_iff_getElem?.mpr hm)
  | some p =>
    rw [he,Option.some_or] at h
    cases h
    exact .inl (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp
      (List.mem_of_find?_eq_some he)))

theorem side_stretch (hj : j ≤ x.t)
    (hf : (D4.stretchFaces L x w rcv i j).zipIdx.find?
      (fun t => decide (a ∈ t.1.tags)) = some (f,n)) :
    D4.baseAt x w a f ≤ x.t ∧ a = D4.physical a.1 ∧
      Side x w L.block.Dc (D4.baseAt x w a f) a.1 := by
  classical
  have ha : a ∈ f.tags := by simpa using List.find?_some hf
  have hmem : f ∈ D4.stretchFaces L x w rcv i j :=
    List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some hf))
  obtain ⟨hstar,_,hb,_⟩ := C1c.stretchFaces_mem hmem
  rw [C1c.baseAt_nonstar a hstar]
  refine ⟨hb.trans hj,?_⟩
  unfold D4.stretchFaces at hf
  dsimp only at hf
  rcases first_scan _ _ (fun b : D4.Face x.V => decide (a ∈ b.tags)) hf with hf|⟨hf,hex⟩
  · obtain ⟨k,_,rfl⟩ := List.mem_map.mp hf
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
    rw [mem_singleton.mp hz]
    exact ⟨rfl,side_pivot x w _ _⟩
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hf
  obtain ⟨hl,hr⟩ := List.mem_range'_1.mp hk
  obtain ⟨z,hz,rfl⟩ := mem_image.mp ha
  refine ⟨rfl,?_⟩
  rcases mem_union.mp hz with hb|hs
  · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
    obtain ⟨hu₁,hu₂⟩ := List.mem_range'_1.mp hu
    exfalso
    apply hex _ (List.mem_map.mpr ⟨u,List.mem_range'_1.mpr ⟨by omega,by omega⟩,rfl⟩)
    exact decide_eq_true (mem_image.mpr ⟨_,mem_singleton_self _,rfl⟩)
  obtain ⟨u,hu,hy⟩ := mem_biUnion.mp hs
  have hu' : u = k := by have := mem_Ico.mp hu; omega
  subst u
  obtain ⟨p,hp,hlen,he⟩ := (mem_filter.mp hy).2
  exact side_walk p hp (hlen.trans (Nat.sub_le _ _)) he

theorem side_star {z : D2.Span} (hz : z.2 ≤ x.t) (hd : 1 ≤ D)
    (hf : f ∈ D4.stars x w rcv z) (ha : a ∈ f.tags) :
    D4.baseAt x w a f ≤ x.t ∧ a = D4.physical a.1 ∧
      Side x w D (D4.baseAt x w a f) a.1 := by
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hf
  obtain ⟨hl,hr⟩ := List.mem_range'_1.mp hk
  obtain ⟨y,hy,rfl⟩ := mem_image.mp ha
  have hdist : x.P.GS.edist (D6.vertex x w k) y ≤ 1 := by
    simpa using P7.altAgy.declBalls_edist_le x hy
  let b := if k < x.t ∧ y = SCB25.bareVtx x.P w (k+1) then k+1
    else if 0 < k ∧ y = SCB25.bareVtx x.P w (k-1) then k-1 else k
  change b ≤ x.t ∧ D4.physical y = D4.physical y ∧ Side x w D b y
  unfold b
  by_cases hn : k < x.t ∧ y = SCB25.bareVtx x.P w (k+1)
  · rw [if_pos hn,hn.2]
    exact ⟨by omega,rfl,side_pivot x w _ _⟩
  rw [if_neg hn]
  by_cases hp : 0 < k ∧ y = SCB25.bareVtx x.P w (k-1)
  · rw [if_pos hp,hp.2]
    exact ⟨by omega,rfl,side_pivot x w _ _⟩
  rw [if_neg hp]
  refine ⟨by omega,rfl,?_⟩
  rcases SimpleGraph.edist_le_one_iff_adj_or_eq.mp hdist with h|h
  · refine ⟨[D6.vertex x w k,y],⟨rfl,by simp [h.ne],?_,by simp [hd],?_,?_⟩,by simp⟩
    · exact List.IsChain.cons_cons h (List.isChain_singleton _)
    · exact fun hk' he => hn ⟨hk',Option.some.inj he⟩
    · exact fun hk' he => hp ⟨hk',Option.some.inj he⟩
  rw [← h]
  exact side_pivot x w _ _

theorem side_contact {r : RowD} {A : List x.V} {s : Fin d}
    (hw : x.P.live w) (hi : r.pos ≤ x.t) (hk : k ≤ x.t)
    (ha : A ∈ D4.arms x w r.pos s false) (hl : A.length ≤ r.traj+3)
    (he : D4.mainLeg r = A.map vEnc)
    (hs : Side x w L.block.Dc k (lastSite x (D4.mainLeg r)))
    (ht : D4.shifted x w r.pos (D4.mainLeg r) k) :
    Contact L.block x w r := by
  obtain ⟨y,rest,hy,hA,hnd⟩ := C1c.arms_spec x w ha
  have hne : A ≠ [] := by rw [hA]; simp
  have hleg := leg_of_arm hw hi ha
  have harm : IsArm (geom x w) r.pos A := by
    refine ⟨hleg.head,hnd,hleg.chain,fun h => ?_⟩
    rw [hA]
    exact fun e => D1.slotRoot_ne_pred x w hy h (Option.some.inj e)
  rw [he] at hs
  simp only [lastSite,List.getLast?_map,List.getLast?_eq_some_getLast hne,
    Option.map_some,vDec_vEnc,Option.getD_some] at hs
  obtain ⟨O,hO,hm⟩ := hs
  refine .inr ⟨k,A,hl,hi,hk,harm,⟨O,_,hO,List.getLast?_eq_some_getLast hne,hm⟩,?_⟩
  unfold D4.shifted at ht
  rw [he,Cut.natural_map_vEnc] at ht
  change r.pos + Filter.natRun (D6.vertex x w) x.t r.pos A ≠ k
  omega

end CritFPTAS.CA1V2J.P22.K.A2.CX
end
