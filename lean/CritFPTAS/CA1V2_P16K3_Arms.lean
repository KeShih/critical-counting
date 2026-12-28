import CritFPTAS.CA1V2_P16_alt_agyR2_Z4Mat
import CritFPTAS.CA1V2_P16_alt_agy_U1Diff
import CritFPTAS.CA1V2_P7K_S4_a
import CritFPTAS.CA1V2_P25_alt_agy_RowsZ4Bounds
import CritFPTAS.CA1V2_P7K_S1_1b_Cut

/-! # Projection of a pair of tree arms

Every physical edge is the image of a tree prefix, except for the
initial pivot edge. We count their union before projection. Distinct
tree edges may project to the same undirected graph edge.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arms
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Proj SCShort ConcreteC
open altAgyR2 P25.altAgy.RowsZ4Bounds
open scoped Classical
open private P25.altAgy.RowsZ4Bounds.legEdges_card_le_legsEdgeCount
  P25.altAgy.RowsZ4Bounds.outputs_good P25.altAgy.RowsZ4Bounds.terms_good
  P25.altAgy.RowsZ4Bounds.alternatives_keep from CritFPTAS.CA1V2_P25_alt_agy_RowsZ4Bounds
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
set_option autoImplicit false
variable {d m : ℕ}

theorem atSlot (x : Instc d) (w : Word d x.t) (L : Plan d) (wd i : ℕ)
    (name : Option (TieName d)) (s : Fin d) {q : D4.Inc d} (hq : q ∈ D4.atSlot L x w wd i name s) :
    q.1.traj = legsEdgeCount q.1 ∧ q.1.legs.length ≤ 2 ∧
      ∀ v ∈ q.1.legs, v.length ≤ q.1.traj+3 := by
  obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hq
  obtain ⟨v, hv, hv'⟩ := List.mem_flatMap.mp hr
  obtain ⟨u, hu, hu'⟩ := List.mem_flatMap.mp hv
  obtain ⟨hlegs, _, _, _, _, ht, _⟩ := P25.altAgy.RowsZ4Bounds.terms_good L x w s _ 0 hv'
  obtain ⟨hl, _⟩ := P25.altAgy.RowsZ4Bounds.alternatives_keep hu'
  have hh : u.legs.length ≤ 2 ∧ (∀ vs ∈ u.legs, vs.length ≤ (legEdges vs).toFinset.card + 3) := by
    rcases List.mem_cons.mp hu with rfl | hu
    · simp [D4.vacant]
    have hb := P25.altAgy.RowsZ4Bounds.outputs_good x w i s hu
    exact ⟨hb.1,hb.2.1⟩
  have he : r.legs = u.legs := hlegs.trans hl
  refine ⟨ht,show r.legs.length ≤ 2 by rw [he]; exact hh.1,?_⟩
  intro l hl
  change l ∈ r.legs at hl
  have h1 := hh.2 l (he ▸ hl)
  have h2 := P25.altAgy.RowsZ4Bounds.legEdges_card_le_legsEdgeCount hl
  change l.length ≤ r.traj + 3
  omega

section Edges
variable (x : Instc d) (D : D8.SlotD x.V d)
private def code (z : Pos (d-1)) := vEnc ((CompT11.layLab D.c z).getD D.u)
private def rootEdge := Sym2.mk (vEnc D.u) (code x D [])
private def project (z : Pos (d-1)) :=
  Sym2.mk (code x D (z.take (z.length - 1))) (code x D z)

private theorem edge_mem {z : Pos (d-1)} {l : List ℕ} (hl : D8.arm x D z = some l)
    {e : Sym2 ℕ} (he : e ∈ legEdges l) :
    e = rootEdge x D ∨ ∃ u ∈ routeE z, project x D u = e := by
  unfold D8.arm at hl
  obtain ⟨A,hA,rfl⟩ := Option.map_eq_some_iff.mp hl
  unfold SCShort.armOf at hA
  dsimp only at hA
  cases hm : ((List.range (z.length + 1)).map (fun k => CompT11.layLab D.c (z.take k))).mapM id with
  | none => rw [hm] at hA; simp at hA
  | some vs =>
    rw [hm] at hA
    cases hA
    have hv := P7K.S4.mapM_some hm
    have hlen : vs.length = z.length + 1 := by
      have := congrArg List.length hv
      simpa using this.symm
    have hloc (j : ℕ) (hj : j ≤ z.length) : (vs.map vEnc)[j]? = some (code x D (z.take j)) := by
      have hm' := congrArg (fun ys => ys[j]?) hv
      rw [List.getElem?_map,List.getElem?_range (by omega), Option.map_some,
        List.getElem?_map,List.getElem?_eq_getElem (by omega), Option.map_some] at hm'
      rw [List.getElem?_map,List.getElem?_eq_getElem (by omega), Option.map_some,code,
        Option.some.inj hm',Option.getD_some]
    obtain ⟨⟨a,b⟩,hm',rfl⟩ := List.mem_map.mp he
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hm'
    obtain ⟨ha,hb⟩ := List.getElem?_zip_eq_some.mp hj
    simp only [List.map_cons,List.tail_cons] at ha hb
    have hb' : j ≤ z.length := by
      obtain ⟨h,_⟩ := List.getElem?_eq_some_iff.mp hb
      rw [List.length_map] at h
      omega
    rw [hloc j hb'] at hb
    cases j with
    | zero =>
      left
      simp only [List.getElem?_cons_zero,Option.some.injEq] at ha
      simp only [List.take_zero, Option.some.injEq] at hb
      exact congrArg₂ Sym2.mk ha.symm hb.symm
    | succ j =>
      right
      rw [List.getElem?_cons_succ,hloc j (by omega)] at ha
      refine ⟨z.take (j+1),mem_image.mpr ⟨j,mem_range.mpr (by omega),rfl⟩,?_⟩
      unfold project
      rw [List.length_take,min_eq_left hb',Nat.add_sub_cancel,List.take_take,
        min_eq_left (Nat.le_succ _)]
      exact congrArg₂ Sym2.mk (Option.some.inj ha) (Option.some.inj hb)
end Edges

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d) (D : D8.SlotD x.V d) (r : RowD) (z : Pos (d-1))
local notation "K₀" => (D6.Grid (plan hd Q ε h) p x)
set_option quotPrecheck false in
local notation "e₀" => (D4.undart x (r.matIO.getD (0, 0)).2)
local notation "L₀" => (rowShortLabel hd Q ε h p x D r z)
local notation "R₀" => (D8.terminals x K₀ D none)

private theorem routes :
    (L₀).routes = [z] ∧ ¬(r.ch = .mat ∧ e₀ ∉ SC.Cover.incTags x.P.GS (D8.zVD D z) ∧
        ∃ γ ∈ R₀, D8.occEdgeD D γ = e₀ ∧ D8.arm x D γ = r.legs[1]?) ∨
      ∃ γ ∈ R₀, (L₀).routes = [z,γ] ∧ D8.arm x D γ = r.legs[1]? := by
  unfold rowShortLabel
  dsimp only
  by_cases hc : r.ch = .mat ∧ e₀ ∉ SC.Cover.incTags x.P.GS (D8.zVD D z) ∧
        ∃ γ ∈ R₀, D8.occEdgeD D γ = e₀ ∧ D8.arm x D γ = r.legs[1]?
  · refine Or.inr ⟨_,hc.2.2.choose_spec.1,?_,hc.2.2.choose_spec.2.2⟩
    cases r.alt <;> simp only [dif_pos hc,ShortLabel.routes]
  · refine Or.inl ⟨?_,hc⟩
    cases r.alt <;> simp only [dif_neg hc,ShortLabel.routes]

theorem joint_le (hz : D8.arm x D z = some (D4.mainLeg r)) (ht : r.traj = legsEdgeCount r)
    (hl : r.legs.length ≤ 2) (hc : r.ch = .mat)
    (hp : ∀ b, r.legs[1]? = some b → e₀ ∉ SC.Cover.incTags x.P.GS (D8.zVD D z) ∧
      ∃ γ ∈ R₀, D8.occEdgeD D γ = e₀ ∧ D8.arm x D γ = r.legs[1]?) :
    r.traj ≤ (L₀).m0 + 1 := by
  let S := (L₀).routes.foldr (fun a T => routeE a ∪ T) ∅
  have hs (a) (ha : a ∈ (L₀).routes) : routeE a ⊆ S := by
    unfold S
    generalize (L₀).routes = l at *
    induction l with
    | nil => contradiction
    | cons t ts ih =>
      rw [List.foldr_cons]
      rcases List.mem_cons.mp ha with rfl|ha
      · exact subset_union_left
      exact Subset.trans (ih ha) subset_union_right
  have hleg (l) (hm : l ∈ r.legs) : ∃ u ∈ (L₀).routes, D8.arm x D u = some l := by
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hm
    have hlt := (List.getElem?_eq_some_iff.mp hj).choose
    have hcases := routes hd Q ε h p x D r z
    have hj' : j = 0 ∨ j = 1 := by omega
    rcases hj' with rfl|rfl
    · have he : D4.mainLeg r = l := by
        unfold D4.mainLeg
        rw [List.head?_eq_getElem?,hj]
        rfl
      refine ⟨z,?_,he ▸ hz⟩
      rcases hcases with ⟨he,_⟩|⟨_,_,he,_⟩ <;> simp [he]
    rcases hcases with ⟨_,hn⟩|⟨γ,_,he,ha⟩
    · exact (hn ⟨hc,hp l hj⟩).elim
    · exact ⟨γ,by simp [he],ha.trans hj⟩
  rw [ht,legsEdgeCount]
  change _ ≤ S.card + 1
  refine le_trans ?_ ((card_insert_le (rootEdge x D) (S.image (project x D))).trans
    (Nat.add_le_add_right card_image_le 1))
  apply card_le_card
  intro e he
  obtain ⟨l,hl,he⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp he)
  obtain ⟨u,hu,ha⟩ := hleg l hl
  rcases edge_mem x D ha he with he|⟨a,ha,he⟩
  · exact mem_insert.mpr (Or.inl he)
  exact mem_insert.mpr (Or.inr (mem_image.mpr ⟨a,hs u hu ha,he⟩))

open private altAgy.arm_total_u1 from CritFPTAS.CA1V2_P16_alt_agy_U1Diff

private theorem pin_total {γ : Pos (d-1)} (hγ : γ ∈ R₀) : ∃ leg, D8.arm x D γ = some leg := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  exact altAgy.arm_total_u1 x D γ (mem_filter.mp hγ).2

theorem joint_upper (hz : D8.arm x D z = some (D4.mainLeg r)) :
    (L₀).m0 ≤ (D4.mainLeg r).length - 2 + (((r.legs[1]?).getD []).length - 2) := by
  have he := altAgyR2.arm_length_eq x D hz
  unfold ShortLabel.m0
  rcases routes hd Q ε h p x D r z with ⟨hr,_⟩|⟨γ,hγ,hr,ha⟩
  · simp [hr,unionLen,routeE_card,he]
  obtain ⟨v,hv⟩ := pin_total hd Q ε h p x D hγ
  have hb := altAgyR2.arm_length_eq x D hv
  rw [hr,ha.symm.trans hv,Option.getD_some]
  simp only [unionLen,List.foldr_cons,List.foldr_nil,union_empty]
  refine (card_union_le ..).trans ?_
  rw [routeE_card,routeE_card]
  omega

end CritFPTAS.CA1V2J.P16.P16K3.Arms
end

/-! # Counting the common prefix from the issuing pivot

Two arms in the same slot have a common initial path of length one
plus their shared tree depth. An arm without a separate test uses its
own path twice. In either case, the length used for the joint energy
is exactly the sum of the two arm lengths minus this overlap.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Arms
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Proj SCShort ConcreteC
open altAgyR2
open scoped Classical
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
set_option autoImplicit false

variable {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (D : D8.SlotD x.V d)

theorem common (z y : Pos (d-1)) {A B : List ℕ}
    (ha : D8.arm x D z = some A) (hb : D8.arm x D y = some B)
    (a : ℕ) (h : a ≤ (routeE z ∩ routeE y).card) :
    A.take (a+2) = B.take (a+2) := by
  unfold D8.arm at ha hb
  obtain ⟨vs,hv,rfl⟩ := Option.map_eq_some_iff.mp ha
  obtain ⟨ws,hw,rfl⟩ := Option.map_eq_some_iff.mp hb
  obtain ⟨_,hv0,hvj⟩ := P7K.S1.Cut.armOf_spec hv
  obtain ⟨_,hw0,hwj⟩ := P7K.S1.Cut.armOf_spec hw
  have hl := h.trans (inter_card_le_left z y)
  have hr := h.trans (inter_card_le_right z y)
  apply List.ext_getElem?
  intro j
  by_cases hj : j < a + 2
  · rw [List.getElem?_take_of_lt hj,List.getElem?_take_of_lt hj,
      List.getElem?_map,List.getElem?_map]
    cases j with
    | zero => rw [← List.head?_eq_getElem?,← List.head?_eq_getElem?,hv0,hw0]
    | succ j =>
      have hp := (take_prefix_iff_le_inter z y (k := j) (by omega)).mpr (by omega)
      have he := List.prefix_iff_eq_take.mp hp
      rw [List.length_take,min_eq_left (by omega)] at he
      rw [← hvj _ (by omega), ← hwj _ (by omega), he]
  simp only [List.getElem?_take, if_neg hj]

theorem fork (z y : Pos (d-1)) {A B : List ℕ}
    (ha : D8.arm x D z = some A) (hb : D8.arm x D y = some B) :
    ∃ a, 1 ≤ a ∧ a ≤ A.length-1 ∧ a ≤ B.length-1 ∧
      A.take (a+1) = B.take (a+1) ∧
      unionLen [z,y] + 1 = (A.length-1) + (B.length-1) - a := by
  have hl := inter_card_le_left z y
  have hr := inter_card_le_right z y
  have hu := unionLen_pair_eq z y
  have hv := altAgyR2.arm_length_eq x D ha
  have hw := altAgyR2.arm_length_eq x D hb
  refine ⟨(routeE z ∩ routeE y).card + 1, by omega, by omega, by omega,
    common x D z y ha hb _ le_rfl, by omega⟩

variable (r : RowD) (z : Pos (d-1))
local notation "K₀" => (D6.Grid (plan hd Q ε h) p x)
set_option quotPrecheck false in
local notation "e₀" => (D4.undart x (r.matIO.getD (0, 0)).2)
local notation "A₀" => (D4.mainLeg r)
local notation "B₀" => (D4.testLeg r)
local notation "L₀" => (rowShortLabel hd Q ε h p x D r z)
local notation "R₀" => (D8.terminals x K₀ D none)

theorem joint_prefix (hz : D8.arm x D z = some A₀)
    (hp : ∀ b, r.legs[1]? = some b → r.ch = .mat ∧ e₀ ∉ SC.Cover.incTags x.P.GS (D8.zVD D z) ∧
      ∃ γ ∈ R₀, D8.occEdgeD D γ = e₀ ∧ D8.arm x D γ = r.legs[1]?) :
    ∃ a, 1 ≤ a ∧ a ≤ (A₀).length-1 ∧ a ≤ (B₀).length-1 ∧
      (A₀).take (a+1) = (B₀).take (a+1) ∧
      (L₀).m0 + 1 = ((A₀).length-1) + ((B₀).length-1) - a := by
  unfold ShortLabel.m0
  rcases routes hd Q ε h p x D r z with ⟨hr,hn⟩|⟨γ,hγ,hr,ha⟩
  · have he : B₀ = A₀ := by
      unfold D4.testLeg
      cases hb : r.legs[1]? with
      | none => rfl
      | some b => exact (hn (hp b hb)).elim
    have hl := altAgyR2.arm_length_eq x D hz
    rw [he,hr]
    refine ⟨z.length+1,by omega,by omega,by omega,rfl,?_⟩
    simp [unionLen,routeE_card,hl]
  obtain ⟨v,hv⟩ := pin_total hd Q ε h p x D hγ
  rw [hr,D4.testLeg,ha.symm.trans hv,Option.getD_some]
  exact fork x D z γ hz hv

end CritFPTAS.CA1V2J.P16.P16K3.Arms
end
