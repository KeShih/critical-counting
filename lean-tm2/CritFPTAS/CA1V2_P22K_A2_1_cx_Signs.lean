import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P22K_A2_1_cx_Base

/-!
# Covering all corrections

The pad of a physical correction is an interval of backbone times. The
star of radius two at a margin time needs seven further steps of the
backbone. Thickening that extended interval by radius two connects the
positive witnesses, including witnesses arbitrarily late on the backbone.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A2.CX
open Finset AH AH.N ReadoutAsm CA2 SC.Phi SCLevelsN1518
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {d m : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {r : D11.Record L p x}

section Tube
variable {U : Finset x.V} {v z : x.V} {k : ℕ}

/-- Walk inside a ball without introducing any new vertices. -/
theorem ball_reach (hb : x.P.gsBall k v ⊆ U) (hz : z ∈ x.P.gsBall k v) :
    (x.P.GS.induce (U : Set x.V)).Reachable
      ⟨v,hb (x.P.mem_gsBall_self _ _)⟩ ⟨z,hb hz⟩ := by
  induction k generalizing v with
  | zero =>
    have he : z = v := by simpa [DirectedProblem.gsBall] using hz
    subst z
    exact SimpleGraph.Reachable.refl _
  | succ k ih =>
    have hh : z = v ∨ ∃ y, x.P.GS.Adj v y ∧ z ∈ x.P.gsBall k y := by
      simpa only [DirectedProblem.gsBall,mem_insert,mem_biUnion,SimpleGraph.mem_neighborFinset] using hz
    rcases hh with rfl | ⟨y,hy,hm⟩
    · exact SimpleGraph.Reachable.refl _
    have hsub : x.P.gsBall k y ⊆ U := by
      intro u hu
      apply hb
      rw [DirectedProblem.gsBall]
      exact mem_insert_of_mem (mem_biUnion.mpr ⟨y,by simpa only [SimpleGraph.mem_neighborFinset] using hy,hu⟩)
    have he : (x.P.GS.induce (U : Set x.V)).Adj ⟨v,hb (x.P.mem_gsBall_self _ _)⟩
        ⟨y,hsub (x.P.mem_gsBall_self _ _)⟩ := hy
    exact he.reachable.trans (ih hsub hm)

def tube (x : Instc d) (w : Word d x.t) (i j k : ℕ) :=
  (Icc i j).biUnion fun t => x.P.gsBall k (D6.vertex x w t)

theorem tube_card (x : Instc d) (w : Word d x.t) (i j k : ℕ) :
    (tube x w i j k).card ≤ (j + 1 - i) * (d+2)^k := by
  rw [← Nat.card_Icc]
  exact card_biUnion_le_card_mul _ _ _ fun _ _ => x.P.gsBall_card_le _ _

theorem tube_conn (hw : x.P.live w) (k : ℕ) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ x.t) :
    isConn x.P.GS (tube x w i j k) := by
  let C := tube x w i j k
  let G := x.P.GS.induce (C : Set x.V)
  have hs (t : ℕ) (h : t ∈ Icc i j) : x.P.gsBall k (D6.vertex x w t) ⊆ C :=
    fun _ hz => mem_biUnion.mpr ⟨t,h,hz⟩
  have hm (t : ℕ) (ht : i ≤ t) (ht' : t ≤ j) : D6.vertex x w t ∈ C :=
    hs t (mem_Icc.mpr ⟨ht,ht'⟩) (x.P.mem_gsBall_self _ _)
  let root : (C : Set x.V) := ⟨D6.vertex x w i,hm i le_rfl hij⟩
  have hwalk (t : ℕ) (ht : i ≤ t) (ht' : t ≤ j) :
      G.Reachable root ⟨D6.vertex x w t,hm t ht ht'⟩ := by
    induction t,ht using Nat.le_induction with
    | base => exact SimpleGraph.Reachable.refl _
    | succ t ht ih =>
      have hadj : x.P.GS.Adj (D6.vertex x w t) (D6.vertex x w (t+1)) :=
        (SCB25.bare_path_props x.P w (x.P.sdl_bareLive_of_live w hw)).2.1 t (by omega)
      exact (ih (by omega)).trans (SimpleGraph.Adj.reachable hadj)
  have hreach (u : x.V) (hu : u ∈ C) : G.Reachable root ⟨u,hu⟩ := by
    obtain ⟨t,ht,hz⟩ := mem_biUnion.mp hu
    exact (hwalk t (mem_Icc.mp ht).1 (mem_Icc.mp ht).2).trans (ball_reach (hs t ht) hz)
  exact ⟨⟨_,hm i le_rfl hij⟩,fun u hu v hv => (hreach u hu).symm.trans (hreach v hv)⟩

end Tube

def padStart (w : Word d x.t) (a : D7.SignAddr L p x) :=
  D11.atSite x w a.val.1 - a.val.2[2]?.getD 0

def patch (w : Word d x.t) (a : D7.SignAddr L p x) :=
  let i := padStart w a
  tube x w (i - (L.block.g + 9)) (min x.t (i + D11.padLen x a.val + L.block.g + 9)) 2

theorem pad_info (hw : x.P.live w) (hr : r ∈ D11.records L p x w)
    {a : D7.SignAddr L p x} (ha : a ∈ r.neg) :
    padStart w a ≤ x.t ∧ 1 ≤ D11.padLen x a.val := by
  obtain ⟨_,hsub,_⟩ := Contour.record_data p x L w r hr
  have hm := mem_powerset.mp (mem_filter.mp hsub).1 ha
  obtain ⟨n,_,he⟩ := mem_image.mp (mem_filter.mp hm).2
  let i := procTime (iv L p x n)
  have hi : i.val ∈ D11.pad x w a.val := by
    rw [← he]
    change i.val ∈ D11.pad x w (D9.address L p x w n).val
    rw [address_pad L p x w hw]
    exact rd5_mean_procTime_mem _
  have hh : i.val ∈ Ico (padStart w a) (padStart w a + D11.padLen x a.val) := hi
  obtain ⟨hl,hu⟩ := mem_Ico.mp hh
  exact ⟨hl.trans (Nat.le_of_lt_succ i.isLt),by omega⟩

theorem patch_conn (hw : x.P.live w) (hr : r ∈ D11.records L p x w)
    {a : D7.SignAddr L p x} (ha : a ∈ r.neg) : isConn x.P.GS (patch w a) := by
  have := (pad_info hw hr ha).1
  exact tube_conn hw _ (by omega) (min_le_left _ _)

theorem patch_sub (w : Word d x.t) (a : D7.SignAddr L p x) :
    D11.required L p x w [] {a} ⊆ patch w a := by
  let i := padStart w a
  have hmargin (t : ℕ) (ht : t ∈ D11.margin L p x w [] {a}) :
      t ≤ x.t ∧ i ≤ t + L.block.g + 2 ∧ t ≤ i + D11.padLen x a.val + L.block.g + 2 := by
    obtain ⟨j,hj,hm⟩ := mem_biUnion.mp ht
    have hpad : j ∈ Ico i (i + D11.padLen x a.val) := by
      change j ∈ D11.pad x w a.val
      simpa [D11.core] using hj
    have h₁ := mem_Ico.mp hpad
    have := mem_Icc.mp hm
    omega
  have hcs (c : D11.Claim x.V) (hc : c ∈ D11.claims L p x w [] {a}) :
      ∃ t ∈ D11.margin L p x w [] {a}, D11.starClaim x w t = c := by
    simpa [D11.claims] using hc
  intro z hz
  rcases mem_union.mp hz with hz|hz
  · obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
    refine mem_biUnion.mpr ⟨t,mem_Icc.mpr ?_,x.P.mem_gsBall_self _ _⟩
    change i - (L.block.g + 9) ≤ t ∧ t ≤ min x.t (i + D11.padLen x a.val + L.block.g + 9)
    rcases mem_union.mp ht with ht|ht
    · rcases mem_union.mp ht with ht|ht
      · have := hmargin t ht
        omega
      obtain ⟨c,hc,ht⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp ht)
      obtain ⟨u,hu,rfl⟩ := hcs c hc
      have hm := hmargin u hu
      have ht : t ∈ Icc (u - 7) (min x.t (u + 7)) := mem_toList.mp ht
      have := mem_Icc.mp ht
      omega
    · simp at ht
  obtain ⟨c,hc,hz⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hz)
  obtain ⟨u,hu,rfl⟩ := hcs c hc
  have hm := hmargin u hu
  refine mem_biUnion.mpr ⟨u,mem_Icc.mpr ?_,(mem_inter.mp (mem_toList.mp hz)).1⟩
  change i - (L.block.g + 9) ≤ u ∧ u ≤ min x.t (i + D11.padLen x a.val + L.block.g + 9)
  omega

def patches (w : Word d x.t) (r : D11.Record L p x) := r.neg.biUnion (patch w)

theorem patches_card (hw : x.P.live w) (hr : r ∈ D11.records L p x w) :
    (patches w r).card ≤ (2 * L.block.g + 20) * D11.signCost L p x r.neg * (d+2)^2 := by
  rw [D11.signCost,Finset.mul_sum,Finset.sum_mul]
  refine card_biUnion_le.trans (sum_le_sum ?_)
  intro a ha
  have hh := (pad_info hw hr ha).2
  refine (tube_card x w _ _ _).trans (Nat.mul_le_mul_right _ ?_)
  have hg := Nat.le_mul_of_pos_right (2 * L.block.g + 19) hh
  rw [show 2 * L.block.g + 20 = 2 * L.block.g + 19 + 1 by omega,add_mul,one_mul]
  omega

end CritFPTAS.CA1V2J.P22.K.A2.CX
end
