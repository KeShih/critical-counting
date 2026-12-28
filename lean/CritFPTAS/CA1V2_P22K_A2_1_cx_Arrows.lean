import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P7K_S1_1dG9_Land
import CritFPTAS.CA1V2_P22K_A2_1_cx_Near
import CritFPTAS.SCHrelN_g3Sh_counted
import CritFPTAS.SCHrelN_g3Un_counted
import CritFPTAS.SCHrelN_un_route
import CritFPTAS.d6phiN_filter_splice
import CritFPTAS.GeomG2N_col
import CritFPTAS.GeomG2N_first_simple
import CritFPTAS.GeomG37Defs

/-!
# From a contact to a positive test at the issuer

Use the Hrel splicing and offshoot lemmas on the actual path. The centre
paying the test need not be either endpoint of the reduced route.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A2.CX
open Finset AH AH.N ReadoutAsm CA2 SC.Phi ConcreteD SCLevels Walks
open SC.Hrel
open private GeomG2.N.natRoute_bbList_eq_bbSeg from CritFPTAS.GeomG2N_first_simple
open private SCShort.bbSeg_spec SCShort.aOf_le from CritFPTAS.SCShortN_witness_cap

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {d : ℕ} {x : Instc d} {w : Word d x.t} {i j k R D n : ℕ} {A B : List x.V}

abbrev geom (x : Instc d) (w : Word d x.t) :=
  GeomG2.N.bbFGeom x.P.GS x.t (D6.vertex x w)

theorem along (hw : x.P.live w) (hi : i ≤ x.t) (hj : j ≤ x.t)
    (hl : i ≤ j + R) (hr : j ≤ i + R) :
    x.P.GS.edist (D6.vertex x w i) (D6.vertex x w j) ≤ (R : ℕ∞) := by
  obtain ⟨h,_,ha,hb,hlen⟩ := SCShort.bbSeg_spec x.P.GS (backbone hw) hi hj
  refine (GeomG37.edist_le_of_isChain h.2 ha hb).trans (ENat.natCast_le_natCast.mpr ?_)
  rw [hlen]; split <;> omega

theorem route_cap (hw : x.P.live w) (hi : i ≤ x.t) (hj : j ≤ x.t) (hk : k ≤ x.t)
    (hr : 1 ≤ R)
    (h : CoreCounted x.P.GS (bbList (D6.vertex x w) x.t) n j k A)
    (hball : ∀ z ∈ A, z ∈ Geo3.ballLv x.P.GS (D6.vertex x w i) R) :
    Geo3.aPlus x.P.GS (D6.vertex x w) x.t i ≤ (R : ℕ∞) := by
  obtain ⟨_,_,u,v,hu,hv,hπ⟩ := h
  have he : D6.vertex x w j = u :=
    Option.some.inj ((bb_getElem? (geom x w) hj).symm.trans hu)
  have he' : D6.vertex x w k = v :=
    Option.some.inj ((bb_getElem? (geom x w) hk).symm.trans hv)
  subst u v
  obtain ⟨hp,_,hne⟩ := mem_filter.mp hπ
  rw [GeomG2.N.natRoute_bbList_eq_bbSeg _ _ _ _ hj hk] at hne
  obtain ⟨ha,hb,hnd,hch⟩ := mem_pl.mp hp
  refine SCShort.aOf_le hr ?_
  by_cases h₁ : j + R < i ∨ i + R < j
  · exact Or.inr ⟨j,hj,h₁,hball _ (List.mem_of_mem_head? ha)⟩
  by_cases h₂ : k + R < i ∨ i + R < k
  · exact Or.inr ⟨k,hk,h₂,hball _ (List.mem_of_getLast? hb)⟩
  left
  intro hac
  obtain ⟨hwk,hnd',ha',hb',_⟩ := SCShort.bbSeg_spec x.P.GS (backbone hw) hj hk
  apply hne
  refine GeomG2.list_eq_of_acyclic_induce hac hnd hch ha hb hnd' hwk.2 ha' hb' hball ?_
  intro z hz
  unfold SCShort.bbSeg at hz
  split at hz <;> obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hz <;>
    rw [List.mem_range] at hl <;> apply along hw hi <;> omega


/-- Both orientations can pay, so we can select the longer row. -/
theorem unshifted_cap (hw : x.P.live w) (h : G3Un (geom x w) D i j A B)
    (hr : 1 ≤ R) (hs : (A.length - 1) + D + (B.length - 1) ≤ R) :
    Geo3.aPlus x.P.GS (D6.vertex x w) x.t i ≤ (R : ℕ∞) ∧
    Geo3.aPlus x.P.GS (D6.vertex x w) x.t j ≤ (R : ℕ∞) := by
  let _ : DecidableRel (geom x w).G.Adj := x.P.instDecidableRelAdjGS
  have hij := h.1
  have hj : j ≤ x.t := h.2.1
  have hi := hij.le.trans hj
  obtain ⟨p,c,q,π,hp,hq,hc,hπ,_⟩ := SC.Hrel.N.g3Un_counted (geom x w) h
  have hl : ((π.length - 1 : ℕ) : ℕ∞) ≤ R := by
    obtain ⟨_,_,_,_,_,_,hm⟩ := hπ
    rw [(mem_filter.mp hm).2.1]
    exact ENat.natCast_le_natCast.mpr (by omega)
  have hends : π ∈ pl x.P.GS (D6.vertex x w i) (D6.vertex x w j) := by
    obtain ⟨_,_,u,v,hu,hv,hm⟩ := hπ
    rw [← Option.some.inj ((bb_getElem? (geom x w) hi).symm.trans hu),
      ← Option.some.inj ((bb_getElem? (geom x w) hj).symm.trans hv)] at hm
    exact (mem_filter.mp hm).1
  obtain ⟨ha,hb,_,hch⟩ := mem_pl.mp hends
  refine ⟨route_cap hw hi hi hj hr hπ ?_,route_cap hw hj hi hj hr hπ ?_⟩
  · exact fun z hz => (GeomG37.edist_mem_le_of_isChain hch ha hz).trans hl
  · intro z hz
    change x.P.GS.edist _ _ ≤ _
    rw [SimpleGraph.edist_comm]
    exact (GeomG37.edist_mem_last_le_of_isChain hch hb hz).trans hl

theorem shifted_cap (hw : x.P.live w) (h : G3Sh (geom x w) D i k A)
    (hr : 1 ≤ R) (hs : A.length - 1 + D ≤ R) :
    Geo3.aPlus x.P.GS (D6.vertex x w) x.t i ≤ (R : ℕ∞) := by
  let _ : DecidableRel (geom x w).G.Adj := x.P.instDecidableRelAdjGS
  let t := Filter.natRun (D6.vertex x w) x.t i A
  have hi : i ≤ x.t := h.1
  have hk : k ≤ x.t := h.2.1
  have ht : i + t ≤ x.t := by
    rcases Nat.eq_zero_or_pos t with h₀|h₀
    · omega
    exact natRun_pos_le _ _ _ _ h₀
  obtain ⟨p,q,π,hp,hq,hπ,_⟩ := SC.Hrel.N.g3Sh_counted (geom x w) h
  change t + p < A.length at hp
  refine route_cap hw hi ht hk hr hπ ?_
  obtain ⟨_,_,u,v,hu,_,hm⟩ := hπ
  rw [← Option.some.inj ((bb_getElem? (geom x w) ht).symm.trans hu)] at hm
  obtain ⟨hmem,hlen,_⟩ := mem_filter.mp hm
  obtain ⟨ha,_,_,hch⟩ := mem_pl.mp hmem
  have hdist := along hw hi ht (R := t) (by omega) le_rfl
  intro z hz
  have hz' := GeomG37.edist_mem_le_of_isChain hch ha hz
  refine SimpleGraph.edist_triangle.trans ((add_le_add hdist hz').trans ?_)
  rw [hlen,← Nat.cast_add]
  exact ENat.natCast_le_natCast.mpr (by omega)



open ConcreteC P7K.S1

/-- Test legs can revisit an earlier vertex only at their last step. -/
structure Leg (x : Instc d) (w : Word d x.t) (i : ℕ) (A : List x.V) : Prop where
  head : A.head? = some (D6.vertex x w i)
  chain : A.IsChain x.P.GS.Adj
  simple : A.dropLast.Nodup

theorem Leg.pos (h : Leg x w i A) : 1 ≤ A.length :=
  List.length_pos_of_ne_nil (by rintro rfl; have := h.head; contradiction)

/-- Stop at the first occurrence of a repeated pin. The natural run
can only shorten and the first-edge test is unchanged or vacuous. -/
theorem Leg.simple_take (h : Leg x w i A) :
    ∃ m, 1 ≤ m ∧ (A.take m).Nodup ∧ (A.take m).getLast? = A.getLast? := by
  have hne : A ≠ [] := List.length_pos_iff.mp h.pos
  by_cases hn : A.Nodup
  · exact ⟨A.length,h.pos,by simpa using hn,by simp⟩
  have hmem : A.getLast hne ∈ A.dropLast := by
    by_contra hm
    have he := h.simple.concat hm
    rw [List.concat_eq_append,List.dropLast_concat_getLast] at he
    contradiction
  rw [List.dropLast_eq_take] at hmem
  obtain ⟨m,hml,hm⟩ := List.getElem_of_mem hmem
  rw [List.length_take] at hml
  refine ⟨m+1,by omega,?_,?_⟩
  · have hh : (A.dropLast.take (m+1)).Nodup := h.simple.take
    rw [List.dropLast_eq_take,List.take_take,min_eq_left (by omega)] at hh
    exact hh
  · rw [List.getLast?_take,if_neg (by omega),List.getElem?_eq_getElem (by omega)]
    rw [List.getElem_take] at hm
    simp [List.getLast?_eq_some_getLast hne,hm]

theorem earlier_cap {K : PhiConst2} (hw : x.P.live w) (h₁ : i < j) (h₂ : j ≤ x.t)
    (ha : Leg x w i A) (hb : Leg x w j B)
    (h : D4.earlier K x w i j (A.map vEnc) (B.map vEnc))
    (he : x.P.GS.edist (A.getLast?.getD x.P.root) (B.getLast?.getD x.P.root) ≤
      ((K.Dc + 1 : ℕ) : ℕ∞))
    (hl : A.length - 1 + (K.Dc + 1) + (B.length - 1) ≤ R) :
    Geo3.aPlus x.P.GS (D6.vertex x w) x.t i ≤ (R : ℕ∞) ∧
    Geo3.aPlus x.P.GS (D6.vertex x w) x.t j ≤ (R : ℕ∞) := by
  obtain ⟨m,hm,hma,hme⟩ := ha.simple_take
  obtain ⟨n,hn,hnb,hne⟩ := hb.simple_take
  have ha0 : (A.take m).head? = some (D6.vertex x w i) := by
    rw [List.head?_take,if_neg (by omega),ha.head]
  have hb0 : (B.take n).head? = some (D6.vertex x w j) := by
    rw [List.head?_take,if_neg (by omega),hb.head]
  obtain ⟨hB,hA⟩ := h
  rw [Cut.natural_map_vEnc] at hA
  have hrun := (Nat.add_le_add_right (D1.natRun_take_le (D6.vertex x w) x.t i m A) (K.Dc+1))
  have hnrun : Filter.natRun (D6.vertex x w) x.t i (A.take m) + (K.Dc+1) + 1 ≤ j-i := by omega
  have hfirst : (B.take n).length ≤ 1 ∨ (B.take n)[1]? ≠ some (D6.vertex x w (j-1)) := by
    simp only [List.length_map,List.getElem?_map] at hB
    rw [List.length_take,List.getElem?_take]
    by_cases hle : min n B.length ≤ 1
    · exact Or.inl hle
    refine Or.inr ?_
    rw [if_pos (by omega)]
    intro hh
    exact (hB.resolve_left (by omega)) (by rw [hh]; rfl)
  let a := A.getLast?.getD x.P.root
  let b := B.getLast?.getD x.P.root
  have hra := x.P.GS.reachable_of_edist_ne_top
    (ne_top_of_le_ne_top (ENat.natCast_ne_top _) he)
  obtain ⟨hkw,hk₁,hk₂,hkd,_⟩ := P7.altAgy.geodesic_isGeoMap x a b hra
  have hk : (D8.geodesic x a b).length ≤ K.Dc+1+1 := by
    have := ENat.natCast_le_natCast.mp (hkd.le.trans he)
    omega
  rw [show some a = (A.take m).getLast? from by
    rw [hme]; unfold a; rw [List.getLast?_eq_some_getLast (List.length_pos_iff.mp ha.pos)]; rfl] at hk₁
  rw [show some b = (B.take n).getLast? from by
    rw [hne]; unfold b; rw [List.getLast?_eq_some_getLast (List.length_pos_iff.mp hb.pos)]; rfl] at hk₂
  obtain ⟨p,q,μ,hp,hq,hμ,h₃,h₄,h₅,h₆⟩ := SC.Hrel.N.un_route hma
    ⟨by rintro h; rw [h] at ha0; contradiction,ha.chain.take m⟩ hnb
    ⟨by rintro h; rw [h] at hb0; contradiction,hb.chain.take n⟩ hkw hk₁ hk₂ hk
  refine unshifted_cap hw (A := A.take m) (B := B.take n) (D := K.Dc+1) ?_
    (by omega) (by simp only [List.length_take];omega)
  exact ⟨h₁,h₂,ha0,hb0,⟨_,hkw,hk₁,hk₂,hk⟩,p,q,μ,hp,hq,hμ,h₃,h₄,h₅,h₆,
    Filter.N.filter_splice _ _ _ _ _ _ _ _ _ _ h₁ h₂ (backbone hw).2 ha0 hb0 hfirst hnrun
      hp hq h₃ h₄ hμ.1 h₅⟩


theorem pin_simple (x : Instc d) (pin : Bool) :
    ∀ n (pre : List x.V) z, (pre ++ [z]).Nodup →
      ∀ l ∈ D4.routes x pin n pre z, l.dropLast.Nodup
  | 0, pre, z, hn, l, hl => by
    rw [D4.routes,List.mem_singleton] at hl
    subst l
    rw [List.dropLast_eq_take]; exact hn.take
  | n+1, pre, z, hn, l, hl => by
    rw [D4.routes] at hl
    rcases List.mem_cons.mp hl with rfl|hl
    · rw [List.dropLast_eq_take]; exact hn.take
    obtain ⟨y,_,hy⟩ := List.mem_flatMap.mp hl
    split at hy
    · split at hy
      · rw [List.mem_singleton] at hy
        subst l
        simpa using hn
      · contradiction
    · rename_i hny
      have hn' := hn.concat hny
      rw [List.concat_eq_append] at hn'
      exact pin_simple x pin n _ _ hn' l hy

theorem leg_of_arm (hw : x.P.live w) (hi : i ≤ x.t) {s : Fin d} {pin : Bool}
    (h : A ∈ D4.arms x w i s pin) : Leg x w i A := by
  obtain ⟨y,rest,hz,he⟩ := D1.arms_start x w h
  have ha := P7.altAgy.slotRoot_adj x w hw hi hz
  unfold D4.arms at h
  rw [hz] at h
  refine ⟨by rw [he]; rfl,G9.routes_chain x pin _ _ y ?_ _ h,pin_simple x pin _ _ y ?_ _ h⟩
  · exact List.isChain_pair.mpr ha
  · exact List.nodup_cons.mpr ⟨by simpa using ha.ne,by simp⟩

theorem Leg.take (h : Leg x w i A) (hl : 1 ≤ n) : Leg x w i (A.take n) := by
  refine ⟨by rw [List.head?_take,if_neg (by omega),h.head],h.chain.take n,?_⟩
  have H : (A.dropLast.take (min n A.length - 1)).Nodup := h.simple.take
  rw [List.dropLast_eq_take,List.take_take,min_eq_left (by omega)] at H
  rw [List.dropLast_eq_take,List.length_take,List.take_take,min_eq_left (by omega)]
  exact H

/-- A face given by a pivot or a nonempty prefix of an actual paid leg. -/
def FaceLeg (x : Instc d) (w : Word d x.t) (i t : ℕ) (l : List ℕ) :=
  l = [vEnc (D6.vertex x w i)] ∨ ∃ (A : List x.V), ∃ s pin m, A ∈ D4.arms x w i s pin ∧
    1 ≤ m ∧ l = (A.take m).map vEnc ∧ A.length ≤ t+3

def lastSite (x : Instc d) (l : List ℕ) :=
  (l.getLast?.map (vDec x.P)).getD x.P.root

theorem FaceLeg.decode (hw : x.P.live w) (hi : i ≤ x.t) {l : List ℕ}
    (h : FaceLeg x w i n l) : ∃ A, Leg x w i A ∧ l = A.map vEnc ∧ A.length ≤ n+3 ∧
      lastSite x l = A.getLast?.getD x.P.root := by
  have last (A : List x.V) : lastSite x (A.map vEnc) = A.getLast?.getD x.P.root := by
    unfold lastSite
    rw [List.getLast?_map]
    cases A.getLast? <;> simp [vDec_vEnc]
  rcases h with rfl|⟨A,s,pin,m,ha,hm,rfl,hl⟩
  · exact ⟨[D6.vertex x w i],⟨rfl, List.isChain_singleton _, by simp⟩,rfl,by simp,last [D6.vertex x w i]⟩
  exact ⟨_,(leg_of_arm hw hi ha).take hm,rfl,by rw [List.length_take]; omega,last _⟩


/-- A pair of incident prefixes, or an actual endpoint on an offshoot.
The bound on either arm is in terms of the selected row's edge count. -/
def Contact (K : PhiConst2) (x : Instc d) (w : Word d x.t) (r : RowD) : Prop :=
  (∃ j a b, j ≤ x.t ∧ FaceLeg x w r.pos r.traj a ∧ FaceLeg x w j r.traj b ∧
    D4.unshifted K x w r.pos j a b ∧
    x.P.GS.edist (lastSite x a) (lastSite x b) ≤ ((K.Dc + 1 : ℕ) : ℕ∞)) ∨
  (∃ k, ∃ A : List x.V, A.length ≤ r.traj + 3 ∧ G3Sh (geom x w) K.Dc r.pos k A)

theorem Contact.cap {K : PhiConst2} {r : RowD} (hw : x.P.live w) (hi : r.pos ≤ x.t)
    (h : Contact K x w r) (hl : 2*r.traj + K.Dc + 5 ≤ R) :
    Geo3.aPlus x.P.GS (D6.vertex x w) x.t r.pos ≤ (R : ℕ∞) := by
  rcases h with ⟨j,a,b,hj,ha,hb,h,hc⟩ | ⟨k,A,hlen,h⟩
  · obtain ⟨A,ha',rfl,hla,hea⟩ := ha.decode hw hi
    obtain ⟨B,hb',rfl,hlb,heb⟩ := hb.decode hw hj
    rw [hea,heb] at hc
    rcases h with ⟨hij,h⟩|⟨hij,h⟩
    · exact (earlier_cap hw hij hj ha' hb' h hc (R := R) (by omega)).1
    · rw [SimpleGraph.edist_comm] at hc
      exact (earlier_cap hw hij hi hb' ha' h hc (R := R) (by omega)).2
  · exact shifted_cap hw h (by omega) (by omega)

end CritFPTAS.CA1V2J.P22.K.A2.CX
end
