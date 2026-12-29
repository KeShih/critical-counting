import CritFPTAS.CA1V2_P16K_P2_cx
import CritFPTAS.CA1V2_P16K3_ReqScalarMass
import CritFPTAS.CA1V2_P7K_S1_1d_Geo

/-! The scalar G4 column estimate. For a requested phase both ends
of its dart count. A physical tag needs just its own vertex. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.G4
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K
open scoped Classical
open D4 P7K.S1 P2cx

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
variable {d : ℕ}

section Cover
variable {L : Plan d} {x : Instc d} {w : Word d x.t} {a : Key x.V}

def edge (x : Instc d) (a : Key x.V) : D8.Dart x :=
  (a.1, ConcreteC.vDec x.P (a.2.headD 0))

theorem isDemand {r : RowD} (ht : tagOf x r = some a) : demand r := by
  unfold tagOf at ht
  split at ht
  · rename_i hc
    simp [demand,hc]
  · rename_i hc
    simp [demand,hc]
  · contradiction

theorem output_end {i : ℕ} {s : Fin d} {q : RowD}
    (hq : q ∈ outputs x w i s) (ht : tagOf x q = some a) :
    ∃ A ∈ arms x w i s false, q.legs = [A.map ConcreteC.vEnc] ∧
      A.getLast?.getD x.P.root ∈ ({(edge x a).1, (edge x a).2} : Finset x.V) := by
  obtain ⟨A,hA,hq⟩ := List.mem_flatMap.mp hq
  refine ⟨A,hA,?_⟩
  rcases List.mem_cons.mp hq with rfl | hq
  · change some (physical (ConcreteC.vDec x.P
      (ConcreteC.vEnc (A.getLast?.getD x.P.root)))) = some a at ht
    rw [ConcreteC.vDec_vEnc] at ht
    rw [← Option.some.inj ht]
    exact ⟨rfl,mem_insert_self ..⟩
  obtain ⟨e,he,hq⟩ := List.mem_flatMap.mp hq
  rcases List.mem_cons.mp hq with rfl | hq
  · change some (phase (undart x (dart e))) = some a at ht
    rw [D1.undart_dart] at ht
    rw [← Option.some.inj ht]
    refine ⟨rfl,?_⟩
    have hl := (mem_filter.mp (Finset.mem_toList.mp he)).2.2
    simp only [edge,phase,List.headD_cons,ConcreteC.vDec_vEnc,mem_insert,mem_singleton]
    exact hl.imp Eq.symm Eq.symm
  obtain ⟨⟨e',test⟩,_,he'⟩ := List.mem_filterMap.mp hq
  dsimp only at he'
  split at he'
  · contradiction
  cases he'
  cases ht

theorem slot_end {i wd : ℕ} {s : Fin d} {nm : Option (TieName d)} {q : Inc d}
    (hq : q ∈ atSlot L x w wd i nm s) (ht : tagOf x q.1 = some a) :
    ∃ A ∈ arms x w i s false, q.1.legs = [A.map ConcreteC.vEnc] ∧
      A.getLast?.getD x.P.root ∈ ({(edge x a).1, (edge x a).2} : Finset x.V) := by
  obtain ⟨ℓ,hℓ,t,hv,rfl⟩ := mem_atSlot hq
  obtain ⟨v,hv,hu⟩ := List.mem_flatMap.mp hv
  obtain ⟨b,rfl,-⟩ := mem_alternatives hv
  obtain ⟨T,ρ,k,rfl⟩ := mem_terms hu
  change tagOf x ℓ = some a at ht
  rcases List.mem_cons.mp hℓ with rfl | hℓ
  · cases ht
  exact output_end (q := ℓ) hℓ ht

theorem slot_pin_bare (hw : (x.P.bareRun w).isSome) {i wd : ℕ} (hi : i ≤ x.t)
    {s : Fin d} {nm : Option (TieName d)} {q : Inc d}
    (hq : q ∈ atSlot L x w wd i nm s) (ht : tagOf x q.1 = some a) :
    ∃ t ∈ pins x w (edge x a), q.1.pos = t.2.2.2.1 ∧
      q.1.legs = [t.2.2.2.2.map ConcreteC.vEnc] := by
  obtain ⟨A,hA,hleg,hy⟩ := slot_end hq ht
  have harm := isArm_bare hw hi hA
  have hlen : 1 ≤ A.length := List.length_pos_iff.mpr (by
    intro hnil
    have := harm.1
    rw [hnil] at this
    cases this)
  have hmax := List.Nodup.length_le_card harm.2.1
  have hr : i ∈ range (x.t + 1) := mem_range.mpr (by omega)
  obtain ⟨c,hc⟩ : ∃ c, i ∈ pivots x w (A.length - 1) c := by
    rw [← pivots_union x w (A.length - 1)] at hr
    exact (mem_union.mp hr).elim (fun h => ⟨true,h⟩) (fun h => ⟨false,h⟩)
  refine ⟨⟨A.getLast?.getD x.P.root,A.length - 1,c,i,A⟩,?_,(D1.atSlot_legs hq).2.1,hleg⟩
  refine mem_sigma.mpr ⟨hy,mem_sigma.mpr ⟨mem_range.mpr (show A.length - 1 < Fintype.card x.V by omega),
    mem_sigma.mpr ⟨mem_univ _,mem_sigma.mpr ⟨hc,?_⟩⟩⟩⟩
  change A ∈ SCGeom.armsTo (backbone x w) i (A.length - 1) (A.getLast?.getD x.P.root)
  refine (SCGeom.mem_armsTo _).mpr ⟨harm,by omega,?_⟩
  rw [List.getLast?_eq_some_getLast (List.length_pos_iff.mp hlen)]
  rfl

theorem slot_pin (hw : x.P.live w) {i wd : ℕ} (hi : i ≤ x.t)
    {s : Fin d} {nm : Option (TieName d)} {q : Inc d}
    (hq : q ∈ atSlot L x w wd i nm s) (ht : tagOf x q.1 = some a) :
    ∃ t ∈ pins x w (edge x a), q.1.pos = t.2.2.2.1 ∧
      q.1.legs = [t.2.2.2.2.map ConcreteC.vEnc] := by
  exact slot_pin_bare ((SC.KID.bare_path_simple x.P w).1 hw) hi hq ht

end Cover

section Column
variable {ι : Type} (hd : 2 ≤ d) (x : Instc d) (w : Word d x.t)
    (I : Finset ι) (row : ι → Inc d) (v : ι → ℝ)

/-- All rows in one scalar column with the same issuing time and arm. -/
def through (x : Instc d) (I : Finset ι) (row : ι → Inc d) (a : Key x.V) (i : ℕ)
    (A : List x.V) :=
  I.filter fun z => tagOf x (row z).1 = some a ∧ (row z).1.pos = i ∧
    (row z).1.legs = [A.map ConcreteC.vEnc]

include hd in
theorem column_bare (hw : (x.P.bareRun w).isSome) (hv : ∀ z, 0 ≤ v z)
    (a : Key x.V) {K : ℝ} (hK : 0 ≤ K)
    (hrows : ∀ z ∈ I, tagOf x (row z).1 = some a →
      ∃ t ∈ pins x w (edge x a), (row z).1.pos = t.2.2.2.1 ∧
        (row z).1.legs = [t.2.2.2.2.map ConcreteC.vEnc])
    (hcost : ∀ i r c (A : List x.V) (y : x.V), i ∈ pivots x w r c →
      A ∈ SCGeom.armsTo (backbone x w) i r y →
        ∑ z ∈ through x I row a i A, v z ≤ K * allowance d r c) :
    ReqScalar.incoming x I row v a ≤ K := by
  let S := fun t : Pin x => through x I row a t.2.2.2.1 t.2.2.2.2
  have hsub : I.filter (fun z => tagOf x (row z).1 = some a) ⊆
      (pins x w (edge x a)).biUnion S := by
    intro z hz
    obtain ⟨hz,ht⟩ := mem_filter.mp hz
    obtain ⟨t,hm,hp⟩ := hrows z hz ht
    exact mem_biUnion.mpr ⟨t,hm,mem_filter.mpr ⟨hz,ht,hp⟩⟩
  unfold ReqScalar.incoming
  rw [← sum_filter]
  calc
    _ ≤ ∑ z ∈ (pins x w (edge x a)).biUnion S, v z :=
      sum_le_sum_of_subset_of_nonneg hsub fun z _ _ => hv z
    _ ≤ ∑ t ∈ pins x w (edge x a), ∑ z ∈ S t, v z :=
      SCArms.N.geo_cnt_sum_biUnion_le _ S v hv
    _ ≤ ∑ t ∈ pins x w (edge x a), K * price x t := by
      refine sum_le_sum fun t ht => ?_
      rcases t with ⟨y,r,c,i,A⟩
      simp only [pins,mem_sigma] at ht
      exact hcost i r c A y ht.2.2.2.1 ht.2.2.2.2
    _ ≤ K := by
      rw [← mul_sum]
      exact mul_le_of_le_one_right hK (all_prices_bare hd x w hw _)

include hd in
theorem column (hw : x.P.live w) (hv : ∀ z, 0 ≤ v z)
    (a : Key x.V) {K : ℝ} (hK : 0 ≤ K)
    (hrows : ∀ z ∈ I, tagOf x (row z).1 = some a →
      ∃ t ∈ pins x w (edge x a), (row z).1.pos = t.2.2.2.1 ∧
        (row z).1.legs = [t.2.2.2.2.map ConcreteC.vEnc])
    (hcost : ∀ i r c (A : List x.V) (y : x.V), i ∈ pivots x w r c →
      A ∈ SCGeom.armsTo (backbone x w) i r y →
        ∑ z ∈ through x I row a i A, v z ≤ K * allowance d r c) :
    ReqScalar.incoming x I row v a ≤ K := by
  exact column_bare hd x w I row v ((SC.KID.bare_path_simple x.P w).1 hw) hv a hK hrows hcost
end Column

end CritFPTAS.CA1V2J.P16.P16K3.G4
end
