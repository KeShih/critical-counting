import CritFPTAS.CA1V2_P16K3_ReqPrices
import CritFPTAS.CA1V2_P16K_P2_cx

/-! A demand leg contributing to the discounted price satisfies the past cap.
Change rows use the depth enumerated by D4. The remaining rows use the
physical slot or the low-range part of the U2 split. -/

noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRead
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K P7K
open Classical altAgy altAgyR2
set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 4096
variable {d m : ℕ}

section Geometry
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}

private theorem output_static {i : ℕ} {s : Fin d} {u : RowD}
    (hu : u ∈ D4.vacant i s .fore :: D4.outputs x w i s) : u.term = .static := by
  rcases List.mem_cons.mp hu with rfl | hu
  · rfl
  obtain ⟨_,_,hu⟩ := List.mem_flatMap.mp hu
  rcases List.mem_cons.mp hu with rfl | hu
  · rfl
  obtain ⟨_,_,hu⟩ := List.mem_flatMap.mp hu
  rcases List.mem_cons.mp hu with rfl | hu
  · rfl
  obtain ⟨⟨_,_⟩,_,he⟩ := List.mem_filterMap.mp hu
  dsimp only at he
  split at he
  · contradiction
  cases he
  rfl

theorem slot_change_cap {wd i : ℕ} {name : Option (TieName d)}
    {s : Fin d} {q : D4.Inc d} (hq : q ∈ D4.atSlot L x w wd i name s)
    (hz : q.1.term = .z4) :
    (q.1.rho : ℕ∞) ≤ Geo3.capHi x.P.GS (D6.vertex x w) L.Cm q.1.pos := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  obtain ⟨v,hv,hvr⟩ := List.mem_flatMap.mp hr
  obtain ⟨u,hu,huv⟩ := List.mem_flatMap.mp hv
  have hst : v.term = .static := by
    have h₀ := output_static hu
    rcases S3w.alternatives_form huv with rfl | ⟨k,b,_,rfl⟩ <;> exact h₀
  change r.term = .z4 at hz
  unfold D4.terms at hvr
  rcases List.mem_cons.mp hvr with rfl | hvr
  · exact (CTerm.noConfusion (hst.symm.trans hz))
  rcases List.mem_append.mp hvr with hvr | hvr
  · split at hvr
    · rcases List.mem_append.mp hvr with hvr | hvr
      · split at hvr
        · cases hvr
        · rcases List.mem_singleton.mp hvr with rfl
          cases hz
      · obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hvr
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hj
        rcases hj with rfl | rfl <;> cases hz
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hvr
      cases hz
    · rcases List.mem_cons.mp hvr with rfl | hvr
      · cases hz
      · obtain ⟨j,_,rfl⟩ := List.mem_map.mp hvr
        cases hz
  obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hvr
  have hk' : k ≤ Geo3.rhoN4 x.P.GS (bareVtx x.P w) (D4.depth x w v.pos s)
      L.Cm L.Cp x.t v.pos := by
    split at hk
    · exact (List.mem_singleton.mp hk).le
    · exact Nat.le_of_lt_succ (List.mem_range.mp hk)
  exact (rho_le_caps_of_rhoN4 x.P.GS (bareVtx x.P w) hk').2

theorem demand_geometry {c : List (Part d x.t)}
    (hc : c ∈ D4.decorate L p x w (c.map Part.hist))
    {I : Part d x.t} (hi : I ∈ c) {e : D4.Inc d} (he : e ∈ D4.rows I.recd)
    (hde : D4.demand e.1) :
    (∃ s : Fin d, ∃ A ∈ D4.arms x w e.1.pos s false,
      e.1.legs = [A.map ConcreteC.vEnc]) ∧
    (e.1.term = .z4 → (e.1.rho : ℕ∞) ≤ Geo3.capHi x.P.GS (D6.vertex x w) L.Cm e.1.pos) := by
  obtain ⟨fs,wired,hf,hw,_,hc'⟩ := S1.mem_decorate.mp hc
  rw [hc'] at hi
  obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hi
  obtain ⟨F,hF,hg⟩ := S3w.forall₂_mem hw hG
  obtain ⟨_,_,hfr⟩ := S3w.forall₂_mem hf hF
  change e ∈ D4.rows G.recd at he
  obtain ⟨qs,hqs,rfl⟩ := S3w.wire_rows hg
  change e ∈ D4.rows (D4.project F.recd.base qs) at he
  rw [S3w.rows_project] at he
  obtain ⟨e₀,he₀,ha⟩ := S3w.forall₂_mem hqs he
  have hs := S3w.arrows_same ha
  have hm : D4.demand e₀.1 := by simpa only [D4.demand,hs.ch] using hde
  rcases S1.Geo.frame_row_shape x w hfr he₀ with hstop | ⟨wd,nm,s,hslot,_⟩
  · simp [D4.demand,hstop.1] at hm
  obtain ⟨A,hA,hlegs,_,_,_,hpos,_⟩ := S1.C1c.atSlot_demand hslot hm
  rw [hs.pos,hs.legs,hs.rho,hs.term]
  exact ⟨⟨s,A,hpos.symm ▸ hA,hlegs⟩,slot_change_cap hslot⟩

private theorem arm_traj {i : ℕ} {s : Fin d} {A : List x.V}
    (hA : A ∈ D4.arms x w i s false) {r : RowD}
    (ht : r.traj = legsEdgeCount r) (hl : r.legs = [A.map ConcreteC.vEnc]) :
    r.traj = (D4.mainLeg r).length - 1 := by
  obtain ⟨_,_,_,_,hnd⟩ := S1.C1c.arms_spec x w hA
  rw [ht]
  simpa [legsEdgeCount,D4.mainLeg,hl] using legEdges_map_vEnc_card_of_nodup x hnd

theorem slot_traj (L : Plan d) (x : Instc d) (w : Word d x.t) (wd i : ℕ)
    (name : Option (TieName d)) (s : Fin d) (q : D4.Inc d)
    (hq : q ∈ D4.atSlot L x w wd i name s) (hde : D4.demand q.1) :
    q.1.traj = (D4.mainLeg q.1).length - 1 := by
  obtain ⟨A,hA,hl,_⟩ := S1.C1c.atSlot_demand hq hde
  exact arm_traj hA (S3w.atSlot_facts hq).2.2.2.2.traj hl

private theorem leg_length_le_depth (a : D8.Request x)
    {z : SC.Proj.Pos (d-1)} (hz : z ∈ SC.Proj.nodes (D8.T0D (D8.tree x a)))
    (ha : D8.arm x (D8.tree x a) z = some (D4.mainLeg a.inc.1)) :
    (D4.mainLeg a.inc.1).length - 2 ≤ a.inc.1.rho := by
  have hl := arm_length_eq x (D8.tree x a) ha
  have hm := (S1.D1.length_lt_mx hz).trans_le (P7.tree_height x a)
  omega

private theorem demand_depth_zero (η : D6.Sample L p x) (J : IRec2 d) (e : D4.Inc d)
    (hch : e.1.ch = .phys ∨ e.1.ch = .aux) (idx : D6.Index d x.t) (n : ℕ)
    (hn : n < (D4.mainLeg e.1).length - 2) :
    unitAtDepth L p x w η J e.1 idx n none = 0 := by
  rcases hch with hc | hc <;> simp only [unitAtDepth,hc]
  all_goals
    refine sum_eq_zero fun z hz => if_neg ?_
    intro ha
    exact hn.not_ge (leg_length_le_depth (x := x)
      ⟨w,J,({e.1 with rho := n},e.2),idx⟩ hz ha)

private theorem demand_before_cap (η : D6.Sample L p x) (J : IRec2 d) (e : D4.Inc d)
    (hch : e.1.ch = .phys ∨ e.1.ch = .aux) (idx : D6.Index d x.t) (hp : e.1.pos = posOf x idx)
    (ht : (D4.mainLeg e.1).length - 2 ≤ D4.lowRange L e.1)
    (hne : unitBefore L p x w η J e.1 idx ≠ 0) :
    (((D4.mainLeg e.1).length - 2 : ℕ) : ℕ∞) ≤
      Geo3.capHi x.P.GS (D6.vertex x w) L.Cm e.1.pos := by
  by_contra! hlt
  let rp := D6.actual x w L (D6.observed x L p η).status
  let H := Geo3.capHi x.P.GS (D6.vertex x w) L.Cm e.1.pos
  let S := (min (rp.F.R idx : ℕ∞) H).toNat
  let ρ := D6.cap x w L rp idx
  have hρ : (ρ : ℕ∞) ≤ H := by
    unfold ρ D6.cap Geo3.rhoN4 Probe3LEVELS.rhoCap
    refine (ENat.natCast_toNat_le_self _).trans ?_
    cases hf : D6.physical x w idx with
    | none =>
      have hR : rp.F.R idx = 0 := by
        change SCTransport.rIdx d (D6.weight x w idx (D6.physical x w idx)) = 0
        simp [hf,D6.weight,SCTransport.rIdx]
      rw [hR,Nat.cast_zero]
      exact (min_le_left _ _).trans bot_le
    | some l =>
      have hpos : rp.F.pos idx = e.1.pos := by
        change ((D6.physical x w idx).map Prod.fst).getD idx.st = _
        rw [hf,hp,(d6_physical_pos_eq_posOf x w idx hf).1]
        rfl
      rw [hpos]
      exact (min_le_right _ _).trans (min_le_left _ _)
  have hS : (S : ℕ∞) ≤ H := (ENat.natCast_toNat_le_self _).trans (min_le_right _ _)
  have h₁ : ρ < (D4.mainLeg e.1).length - 2 := by exact_mod_cast hρ.trans_lt hlt
  have h₂ : S < (D4.mainLeg e.1).length - 2 := by exact_mod_cast hS.trans_lt hlt
  have hz := demand_depth_zero (w := w) η J e hch idx ρ h₁
  have hs := demand_depth_zero (w := w) η J e hch idx S h₂
  let g := SCStops.gOf 3 (e.1.traj + (e.1.alt.map Prod.fst).getD 0)
  let y := P7.Matrix.env L p x η (P7.Matrix.initial L p x)
  let ℓ := D8.first L p x w y idx g (rp.F.R idx) (g + L.block.Dc)
  have he := P2cx.u2_zero (fun n => unitAtDepth L p x w η J e.1 idx n none)
    ρ S ℓ (D4.lowRange L e.1) (rp.F.R idx) (h₁.trans_le ht) (h₂.trans_le ht) hz hs e.1.term
  apply hne
  rcases hch with hc | hc <;> simp only [unitBefore,hc]
  all_goals
    split
    · split
      · exact hz
      · rfl
    · exact he
end Geometry

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)
local notation "ρ₀" => (rate hd ε h)

theorem demand_traj (c : List (Part d x.t)) (o : P7.Occ x c) (_hr : 1 ≤ p.R)
    (hc : c ∈ D8.placements L₀ p x w) (hde : D4.demand ((P7.ordered x c).get o).2.1) :
    let e := (P7.ordered x c).get o
    e.2.1.traj = (D4.mainLeg e.2.1).length - 1 := by
  obtain ⟨I,hI,q,hq,heq⟩ := S4c.mem_ordered x (List.get_mem (P7.ordered x c) o)
  have hdv := (of_decide_eq_true (List.mem_filter.mp hc).2).resolve_left (List.ne_nil_of_mem hI)
  rw [heq] at hde ⊢
  obtain ⟨s,A,hA,hl⟩ := (demand_geometry hdv.1 hI hq hde).1
  exact arm_traj hA ((hdv.2.1 I hI).1.2.2.2.1 q.1 (List.of_mem_zip hq).1) hl

private theorem change_cap (c : List (Part d x.t)) (e : P7.Entry d)
    (hch : e.2.1.ch = .phys ∨ e.2.1.ch = .aux)
    (hr : (e.2.1.rho : ℕ∞) ≤ Geo3.capHi x.P.GS (D6.vertex x w) (L₀).Cm e.2.1.pos)
    (hne : zPrice hd Q ε h p x w c (fun _ => ρ₀⁻¹) e ≠ 0) :
    (((D4.mainLeg e.2.1).length - 2 : ℕ) : ℕ∞) ≤
      Geo3.capHi x.P.GS (D6.vertex x w) (L₀).Cm e.2.1.pos := by
  let a := P7.ask x w hd e
  have hpos : 0 < z10RowBound hd Q ε h p x w (fun _ => ρ₀⁻¹) e := by
    have hn := zPrice_nn hd Q ε h p x w c (fun _ => inv_nonneg.mpr (rate_pos hd ε h).le) e
    exact (lt_of_le_of_ne hn hne.symm).trans_le (min_le_left _ _)
  have hlabel : reqShortLabel hd Q ε h p x a ≠ none := by
    intro he
    unfold z10RowBound at hpos
    dsimp only at hpos
    rw [he] at hpos
    exact (lt_irrefl _ hpos)
  have hex : ∃ z ∈ SC.Proj.nodes (D8.T0D (D8.tree x a)),
      D8.arm x (D8.tree x a) z = some (D4.mainLeg a.inc.1) := by
    by_contra hn
    apply hlabel
    change a.inc.1.ch = .phys ∨ a.inc.1.ch = .aux at hch
    rcases hch with hc | hc <;> simp only [reqShortLabel,hc,dif_neg hn]
  obtain ⟨_,hz,ha⟩ := hex
  exact (Nat.cast_le.mpr (leg_length_le_depth (x := x) a hz ha)).trans hr

set_option maxHeartbeats 1800000

/-- Every nonzero demand price uses an arm whose pivot is in the
past-cap class, including the change terms with an ordinary reduced depth. -/
theorem demand_cap (η : D6.Sample (plan hd Q ε h) p x) (H : Fin (x.t+1) → ℝ)
    (c : List (Part d x.t)) (o : P7.Occ x c) (hr : 1 ≤ p.R) (hc : c ∈ D8.placements L₀ p x w)
    (hde : D4.demand ((P7.ordered x c).get o).2.1)
    (hne : ReqRead.capped hd Q ε h p x w η H c o ≠ 0) :
    let e := (P7.ordered x c).get o
    e.2.1.pos ∈ SCGeom.Jcap (P2cx.backbone x w) ConcreteCA1.L.CmT 1
      ((D4.mainLeg e.2.1).length - 1) := by
  let e := (P7.ordered x c).get o
  have he : e ∈ P7.ordered x c := List.get_mem _ o
  have hlt := entry_lt hd Q ε h p x w c hr hc he
  have hch : e.2.1.ch = .phys ∨ e.2.1.ch = .aux := of_decide_eq_true hde
  refine mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_lt hlt),?_⟩
  change (((D4.mainLeg e.2.1).length - 1 - 1 : ℕ) : ℕ∞) ≤
    Geo3.capHi x.P.GS (D6.vertex x w) (L₀).Cm e.2.1.pos
  rw [Nat.sub_sub]
  have hg : ((D4.mainLeg e.2.1).length - 2 ≤ D4.lowRange L₀ e.2.1) ∧
      (e.2.1.term = .z4 → (e.2.1.rho : ℕ∞) ≤
        Geo3.capHi x.P.GS (D6.vertex x w) (L₀).Cm e.2.1.pos) := by
    obtain ⟨I,hI,q,hq,heq⟩ := S4c.mem_ordered x he
    have hdv := (of_decide_eq_true (List.mem_filter.mp hc).2).resolve_left (List.ne_nil_of_mem hI)
    have hdq : D4.demand q.1 := by
      have he' : D4.demand e.2.1 := hde
      rw [heq] at he'
      exact he'
    obtain ⟨⟨s,A,hA,hl⟩,hz⟩ := demand_geometry hdv.1 hI hq hdq
    have hM : 1 ≤ (L₀).M := le_trans (by decide : 1 ≤ 4) (D0.stopSlope_ge hd)
    have hmain : D4.mainLeg q.1 = A.map ConcreteC.vEnc := by rw [D4.mainLeg,hl]; rfl
    obtain ⟨_,_,_,_,hnd⟩ := S1.C1c.arms_spec x w hA
    rw [heq]
    exact ⟨P2cx.leg_le_threshold hM hdv.2 hI hq hnd hmain,hz⟩
  unfold capped at hne
  dsimp only at hne
  by_cases hz : e.2.1.term = .z4
  · rw [if_pos hz] at hne
    exact change_cap hd Q ε h p x w c e hch (hg.2 hz) hne
  have hs : e.2.1.ch ≠ .stop := by rcases hch with hc'|hc' <;> simp [hc']
  have hf : e.2.1.ch ≠ .fore := by rcases hch with hc'|hc' <;> simp [hc']
  rw [if_neg hz,if_neg hs,if_neg hf] at hne
  have hu : unitFixedRow L₀ p x w hd η e ≠ 0 := by
    intro hzero
    apply hne
    rw [hzero,norm_zero,min_eq_left (shortPrice_nn ..),mul_zero]
  cases hi : D6.index x e.1 e.2 with
  | none => exact (hu (by simp [unitFixedRow,hi])).elim
  | some idx =>
    have hp := (valid_index hd Q ε h p x w c hr hc he hi).2
    apply demand_before_cap (w := w) η e.1 e.2 hch idx hp hg.1
    intro hb
    exact hu (by simp [unitFixedRow,hi,hz,hb])

end CritFPTAS.CA1V2J.P16.P16K3.ReqRead
end
