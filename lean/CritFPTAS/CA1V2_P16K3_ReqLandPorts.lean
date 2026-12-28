import CritFPTAS.CA1V2_P16K3_ReqLandCap
import CritFPTAS.CA1V2_P16K3_ReqRoleMatrix
import CritFPTAS.CA1V2_P16K3_TimeArc

/-! # Legal role ports and actual directed contacts

Translate by a fixed signed offset. A receiver whose translated
time falls outside the backbone is sent to its own unused index.
This gives an injection even on labels not supporting a contact.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqLand
open Finset Function AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2
open Predict P16K P16K.P2cx P7K P7K.S1 P22.K.A2.CX ConcreteC ReqRole
open ConcreteCA1.L (CmT)
open private MatJoint.layer_overlap from CritFPTAS.CA1V2_P16K3_MatPorts
open private P7.named_position from CritFPTAS.CA1V2_P7_Window
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
variable {d t : ℕ} {x : Instc d} {w : Word d x.t} {L : Plan d} {p : Par}
    {c : List (Part d x.t)} {I J : Part d x.t} {q y : D4.Inc d}
    {u v : Atom d x.t}

def shiftMap (t : ℕ) (e : ℤ) : Fin t ↪ ℕ where
  toFun j := if 0 ≤ (j.val:ℤ) + e ∧ (j.val:ℤ) + e ≤ t then
    ((j.val:ℤ) + e).toNat else t + 1 + j.val
  inj' := by
    intro i j he
    apply Fin.ext
    dsimp only at he
    split_ifs at he <;> omega

theorem shiftMap_exact {j : Fin t} {k : ℕ} {e : ℤ}
    (hk : k ≤ t) (he : (j.val : ℤ) + e = k) : shiftMap t e j = k := by
  change (if 0 ≤ (j.val:ℤ) + e ∧ (j.val:ℤ) + e ≤ t then
    ((j.val:ℤ) + e).toNat else t + 1 + j.val) = _
  rw [if_pos (by omega)]
  omega

theorem role_location (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hc : c ∈ D8.placements L p x w) (hi : I ∈ c)
    (hu : u ∈ ReqRole.atoms (canonPart L p I)) (hq : u.row = some q) :
    u.mark ≤ q.1.pos ∧ q.1.pos ≤ u.mark + u.span := by
  obtain ⟨q₀,hq₀,rfl⟩ := row_of_atom hu hq
  have hdec := ((of_decide_eq_true (List.mem_filter.mp hc).2).resolve_left
    (List.ne_nil_of_mem hi)).1
  have hs : u.span = I.recd.base.term.span := by
    rcases mem_atoms.mp hu with rfl | ⟨_,_,rfl⟩ <;> rfl
  have hm : u.mark = I.recd.base.tmark := mark_eq hu
  rw [hs,hm]
  change I.recd.base.tmark ≤ q₀.1.pos ∧ q₀.1.pos ≤ I.recd.base.tmark + I.recd.base.term.span
  have hn : q₀.2.nm ∈ ReqRole.names (D4.terminal I.hist) := by
    rw [← back_names hdec hi]
    exact List.mem_map_of_mem (f := fun r : D4.Inc d => r.2.nm) hq₀
  by_cases hnamed : q₀.2.nm.isSome
  · obtain ⟨hl,hr',_⟩ := P7.named_position L p x hr hg w hc hi
      (List.mem_of_mem_drop hq₀ : q₀ ∈ D4.rows I.recd) hnamed
    have ht : I.recd.base.tmark = I.recd.base.term.s := by
      rw [(ReqLayout.front_spec hdec hi).2.2.1,(ReqScalar.row_parts hdec hi).2.2]
      cases hh : D4.terminal I.hist with
      | ob => simp [hh,ReqRole.names] at hn
      | wd a =>
        cases ha : a.st <;> simp [hh,ReqRole.names,ha] at hn
        all_goals solve | simp [D4.mark,D4.termRec,ha,WSt.cdPiv] | simp [hn] at hnamed
    rw [ht]
    unfold SC.Phi.Rec.span
    omega
  have hnone := Option.not_isSome_iff_eq_none.mp hnamed
  rw [hnone] at hn
  have he : q₀.1.pos = I.recd.base.tmark := by
    rw [(ReqLayout.front_spec hdec hi).2.2.1]
    obtain ⟨b,hb,hmap⟩ := back_orig hdec hi
    have hmem : ReqRole.core q₀ ∈ b.map ReqRole.core :=
      hmap ▸ List.mem_map_of_mem hq₀
    obtain ⟨z,hz,he⟩ := List.mem_map.mp hmem
    have hp := congrArg (fun y : D4.Inc d => y.1.pos) he
    change z.1.pos = q₀.1.pos at hp
    rw [← hp]
    cases hh : D4.terminal I.hist with
    | ob => simp [hh,ReqRole.names] at hn
    | wd a =>
      cases ha : a.st <;> simp [hh,ReqRole.names,ha] at hn
      simp only [D4.terminalRows,hh,ha] at hb
      obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hb
      obtain rfl := List.mem_singleton.mp hz
      simpa [D4.mark,ha,WSt.cdPiv] using (D1.atSlot_legs hf).2.1
  omega

inductive Socket where
  | main (n : ℕ)
  | test (n : ℕ)
  | shift (e : ℤ)
deriving DecidableEq

def Socket.depth : Socket → ℕ
  | .main n | .test n => n
  | .shift _ => 0

def Socket.side : Socket → Bool
  | .test _ => false
  | _ => true

def Socket.valid (y : D4.Inc d) : Socket → Prop
  | .main n => n ≤ (D4.mainLeg y.1).length - 1
  | .test n => y.1.ch = .mat ∧ n ≤ (D4.testLeg y.1).length - 1 - 1
  | .shift _ => True

def Socket.localAt (v : Atom d t) : Socket → Prop
  | .shift e => v.hdr ≠ none ∧ e.natAbs ≤ v.span + stretchWidth v + 1
  | _ => True

def sendLen (q : D4.Inc d) :=
  if q.1.ch = .mat then (D4.testLeg q.1).length - 1 - 1 else (D4.mainLeg q.1).length - 1

def outLen (q : D4.Inc d) :=
  if q.1.ch = .mat then (D4.mainLeg q.1).length - 1 else 0

def sendSide (q : D4.Inc d) : Bool := if q.1.ch = .mat then false else true

def sendPath (x : Instc d) (q : D4.Inc d) :=
  if q.1.ch = .mat then (MatJoint.arm x false q).dropLast else MatJoint.arm x true q

def Socket.recv (x : Instc d) (w : Word d x.t) (y : D4.Inc d) (z : Socket) :=
  if y.1.ch = .fore then [bareVtx x.P w y.1.pos]
  else (MatJoint.arm x z.side y).take (z.depth+1)

def Socket.touch (x : Instc d) (w : Word d x.t) (D : ℕ) (q y : D4.Inc d) : Socket → Prop
  | .shift e => ∃ k ≤ x.t, (y.1.pos:ℤ) + e = k ∧
      SC.Hrel.G3Sh (P2cx.backbone x w) D q.1.pos k (sendPath x q)
  | z => SC.Hrel.RelUn (P2cx.backbone x w) D q.1.pos (sendPath x q)
      y.1.pos (z.recv x w y)

theorem sends_short (hc : c ∈ D8.placements L p x w) (hi : I ∈ c)
    (hu : u ∈ ReqRole.atoms (canonPart L p I)) (he : sends u v) (hq : u.row = some q) :
    q.1.ch = .mat ∨ D4.demand q.1 := by
  obtain ⟨q₀,hq₀,rfl⟩ := row_of_atom hu hq
  obtain ⟨z,hz,ht,_⟩ := he
  rw [hq] at hz
  obtain rfl := Option.some.inj hz
  have hv := P7.valid_of_placement L p x w hc (List.ne_nil_of_mem hi)
  have hsh := short_of_target hv hi (List.mem_of_mem_drop hq₀ : q₀ ∈ D4.rows I.recd) ht
  change q₀.1.ch = .mat ∨ D4.demand q₀.1
  cases hn : q₀.1.ch <;> simp [D4.short,D4.demand,hn] at hsh ⊢

theorem role_socket (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (hdc : 1 ≤ L.block.Dc)
    (hw : (x.P.bareRun w).isSome) (hc : c ∈ D8.placements L p x w)
    (hi : I ∈ c) (hj : J ∈ c) (hu : u ∈ ReqRole.atoms (canonPart L p I))
    (hv : v ∈ ReqRole.atoms (canonPart L p J))
    (he : sends u v) (hq : u.row = some q) (hy : v.row = some y) :
    ∃ z : Socket, z.valid y ∧ z.localAt v ∧ z.touch x w (L.block.Dc+1) q y ∧
      (q.1.ch = .mat → y.1.ch = .mat ∧ q.2.wd ≠ y.2.wd ∧
        z = .main (outLen y) ∧ MatJoint.length q.1 ≤ sendLen q + outLen q) ∧
      (D4.demand q.1 → q.2.nm ≠ none →
        z.depth ≤ L.block.S9 * (sendLen q + L.block.K9)) := by
  rcases sends_short hc hi hu he hq with hm|hsc
  · obtain ⟨hdiff,hy',_,_,_,hl,hr',hm'⟩ := role_matrix hr hg hdc hw hc hi hj hu hv he hq hy hm
    refine ⟨.main (outLen y),?_,trivial,?_,fun _ => ⟨hy',hdiff,rfl,?_⟩,?_⟩
    · simp [Socket.valid,outLen,hy']
    · simp only [Socket.touch,Socket.recv,sendPath,Socket.side,Socket.depth,outLen,hy',hm,
        reduceCtorEq,if_true,if_false]
      rw [← hl,List.take_length]
      exact hr'
    · simpa [sendLen,outLen,hm] using hm'
    · simp [D4.demand,hm]
  have hm : q.1.ch ≠ .mat := by
    have hh : q.1.ch = .phys ∨ q.1.ch = .aux := of_decide_eq_true hsc
    rcases hh with h|h <;> simp [h]
  have hs : sendPath x q = MatJoint.arm x true q := if_neg hm
  obtain ⟨_,hrec⟩ := role_scalar hd hr hg hdc hw hc hi hj hu hv he hq hy hsc
  rcases hrec with ⟨n,hn,hg9,hun⟩|⟨n,hm',hn,hg9,hun⟩|⟨hv',k,hk,hlo,hhi,hsh⟩
  · exact ⟨.main n,hn,trivial,by simpa [Socket.touch,Socket.recv,Socket.depth,Socket.side,hs] using hun,
      fun h => (hm h).elim,fun _ => by simpa [Socket.depth,sendLen,hm] using hg9⟩
  · refine ⟨.test n,⟨hm',hn⟩,trivial,?_,fun h => (hm h).elim,fun _ => ?_⟩
    · simpa [Socket.touch,hs,Socket.recv,Socket.depth,Socket.side,hm'] using hun
    · simpa [Socket.depth,sendLen,hm] using hg9
  obtain ⟨hmk,hend⟩ := role_location hr hg hc hj hv hy
  refine ⟨.shift ((k:ℤ) - y.1.pos),trivial,⟨?_,?_⟩,⟨k,hk,by omega,by rw [hs]; exact hsh⟩,
    fun h => (hm h).elim,fun _ _ => Nat.zero_le _⟩
  · rw [hv']
    simp [primary]
  · omega

section Cap
variable {m : ℕ}

structure Supported (x : Instc d) (w : Word d x.t) (q : D4.Inc d) : Prop where
  pos : q.1.pos < x.t
  chan : q.1.ch ≠ .stop
  fore : q.1.ch = .fore → q.1.legs = []
  main : q.1.ch ≠ .fore → TimeGeo.Capped x w q.1.pos
    ((D4.mainLeg q.1).length - 1) (MatJoint.arm x true q)
  test : q.1.ch = .mat → TimeGeo.Capped x w q.1.pos
    ((D4.testLeg q.1).length - 1 - 1) (MatJoint.arm x false q).dropLast
  overlap : q.1.ch = .mat → 1 ≤ MatJoint.common q.1
  scalar : q.1.ch ≠ .mat → q.1.legs[1]? = none

theorem slot_paths (hw : (x.P.bareRun w).isSome) {wd j : ℕ}
    {s : Fin d} {nm : Option (TieName d)} (hj : j ≤ x.t)
    (hq : q ∈ D4.atSlot L x w wd j nm s) :
    (q.1.ch = .fore → q.1.legs = []) ∧
    (q.1.ch ≠ .mat → q.1.legs[1]? = none) ∧
    (q.1.ch ≠ .fore →
      SC.Hrel.IsArm (P2cx.backbone x w) j (MatJoint.arm x true q) ∧
      SC.Hrel.IsArm (P2cx.backbone x w) j (MatJoint.arm x false q).dropLast) := by
  obtain ⟨_,_,_,⟨h,hl⟩|⟨A,ha,h⟩⟩ := D1.atSlot_legs hq
  · simp [h,hl]
  have hma := P2cx.isArm_bare hw hj ha
  have hta := Arrow.pin_drop_arm hw hj ha
  change _ ∧ _ ∧ (_ →
    SC.Hrel.IsArm (P2cx.backbone x w) j ((D4.mainLeg q.1).map (vDec x.P)) ∧
    SC.Hrel.IsArm (P2cx.backbone x w) j ((D4.testLeg q.1).map (vDec x.P)).dropLast)
  rcases h with ⟨hc|hc,he⟩ | ⟨hc,he|⟨B,hb,he,_⟩⟩
  · simp [hc,D4.mainLeg,D4.testLeg,he,List.map_map,comp_def,vDec_vEnc,hma,hta]
  · simp [hc,D4.mainLeg,D4.testLeg,he,List.map_map,comp_def,vDec_vEnc,hma,hta]
  · simp [hc,D4.mainLeg,D4.testLeg,he,List.map_map,comp_def,vDec_vEnc,hma,hta]
  · have htb := Arrow.pin_drop_arm hw hj hb
    simp [hc,D4.mainLeg,D4.testLeg,he,List.map_map,comp_def,vDec_vEnc,hma,htb]
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
  (x : Instc d) (w : Word d x.t)
  (η : D6.Sample (plan hd Q ε h) p x) (v : ℂ)
local notation "L₀" => (plan hd Q ε h)

theorem role_supported (a : D7.Cover L₀ p x) (H : Fin (x.t+1) → ℝ) (hr : 1 ≤ p.R) (hw : (x.P.bareRun w).isSome)
    {c : List (Part d x.t)} {I : Part d x.t} {u : Atom d x.t}
    (hc : c ∈ D8.placements L₀ p x w) (hi : I ∈ c)
    (hp : ReqRead.partW hd Q ε h p x w η a v H (canonPart L₀ p I) ≠ 0)
    (hu : u ∈ ReqRole.atoms (canonPart L₀ p I)) (hq : u.row = some q) :
    Supported x w q := by
  obtain ⟨ht,hn,hm,hs⟩ := role_capHi hd Q ε h p x w η v a H hr hc hi hp hu hq
  obtain ⟨r,hrb,hclip⟩ := row_of_atom hu hq
  have hr' : r ∈ D4.rows I.recd := List.mem_of_mem_drop hrb
  have he : q.1.ch = r.1.ch ∧ q.1.pos = r.1.pos ∧ q.1.legs = r.1.legs := by
    rw [← hclip]
    exact ⟨rfl,rfl,rfl⟩
  obtain ⟨wd,nm,s,z,hz,hz'⟩ := row_shape hc hi hr' (by rw [he.1] at hn; exact hn)
  have hch := he.1.trans hz'.ch
  have hlegs := he.2.2.trans hz'.legs
  have hj : r.1.pos ≤ x.t := he.2.1 ▸ ht.le
  obtain ⟨hf,hsc,hpaths⟩ := slot_paths hw hj hz
  have harm (b : Bool) : MatJoint.arm x b q = MatJoint.arm x b z := by
    cases b
    · change (D4.testLeg q.1).map (vDec x.P) = (D4.testLeg z.1).map (vDec x.P)
      rw [D4.testLeg,D4.testLeg,D4.mainLeg,D4.mainLeg,hlegs]
    · change (D4.mainLeg q.1).map (vDec x.P) = (D4.mainLeg z.1).map (vDec x.P)
      rw [D4.mainLeg,D4.mainLeg,hlegs]
  refine ⟨ht,hn,?_,?_,?_,?_,?_⟩
  · rw [hch,hlegs]
    exact hf
  · intro hnf
    have ha : SC.Hrel.IsArm (P2cx.backbone x w) q.1.pos (MatJoint.arm x true q) := by
      rw [he.2.1,harm]
      exact (hpaths (hch ▸ hnf)).1
    refine ⟨ha,?_,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_lt ht),?_⟩⟩
    · have hpos := List.length_pos_iff.mpr (Walks.ne_nil_of_head ha.1)
      have hlen : (MatJoint.arm x true q).length = (D4.mainLeg q.1).length :=
        List.length_map (vDec x.P)
      omega
    · rw [show (D4.mainLeg q.1).length - 1 - 2 = (D4.mainLeg q.1).length - 3 by omega]
      by_cases hmat : q.1.ch = .mat
      · exact hm hmat true
      have hde : D4.demand q.1 := by
        cases hh : q.1.ch <;> simp [D4.demand,hh] at hnf hmat hn ⊢
      exact (ENat.natCast_le_natCast.mpr (Nat.sub_le_sub_left (by decide : 2 ≤ 3) _)).trans
        (hs hde)
  · intro hmat
    have ha : SC.Hrel.IsArm (P2cx.backbone x w) q.1.pos
        (MatJoint.arm x false q).dropLast := by
      rw [he.2.1,harm]
      exact (hpaths (by rw [← hch,hmat]; decide)).2
    refine ⟨ha,?_,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_lt ht),?_⟩⟩
    · have hpos := List.length_pos_iff.mpr (Walks.ne_nil_of_head ha.1)
      have hlen : (MatJoint.arm x false q).length = (D4.testLeg q.1).length :=
        List.length_map (vDec x.P)
      rw [List.length_dropLast] at hpos ⊢
      omega
    · exact (ENat.natCast_le_natCast.mpr
        (by omega : (D4.testLeg q.1).length - 1 - 1 - 2 ≤ (D4.testLeg q.1).length - 3)).trans
        (hm hmat false)
  · intro hmat
    have hcom : MatJoint.common q.1 = MatJoint.common z.1 :=
      congrArg (fun Z => MatJoint.common {q.1 with legs := Z}) hlegs
    rw [hcom]
    exact (MatJoint.layer_overlap hz (hch.symm.trans hmat)).1
  · rw [hch,hlegs]
    exact hsc

end Cap

-- Fixed mode arc bridge
open SC.Hrel SCGeom
section Arc
variable {z : Socket}


theorem send_prefix (x : Instc d) (q : D4.Inc d) :
    sendPath x q <+: MatJoint.arm x (sendSide q) q := by
  unfold sendPath sendSide
  split
  · rw [List.dropLast_eq_take]
    exact List.take_prefix _ _
  · exact List.prefix_refl _

theorem recv_prefix (x : Instc d) (w : Word d x.t) (q : D4.Inc d) (z : Socket)
    (hn : q.1.ch ≠ .fore) :
    z.recv x w q <+: MatJoint.arm x z.side q := by
  rw [Socket.recv,if_neg hn]
  exact List.take_prefix _ _

theorem leg_limits (q : D4.Inc d) :
    (D4.mainLeg q.1).length - 1 ≤ MatJoint.length q.1 ∧
    (D4.testLeg q.1).length - 1 ≤ MatJoint.length q.1 := by
  have hh : MatJoint.common q.1 ≤ min ((D4.mainLeg q.1).length - 1)
      ((D4.testLeg q.1).length - 1) := Nat.findGreatest_le _
  unfold MatJoint.length
  omega

theorem socket_length (hz : z.valid q) : z.depth ≤ MatJoint.length q.1 := by
  cases z with
  | main => exact Nat.le_trans hz (leg_limits q).1
  | test => exact Nat.le_trans hz.2 ((Nat.sub_le _ 1).trans (leg_limits q).2)
  | shift => exact Nat.zero_le _

theorem send_length (q : D4.Inc d) : sendLen q ≤ MatJoint.length q.1 := by
  unfold sendLen
  split
  · exact (Nat.sub_le _ 1).trans (leg_limits q).2
  · exact (leg_limits q).1

theorem scalar_degree (h : Supported x w q) (hn : q.1.ch ≠ .mat) :
    sendLen q = MatJoint.length q.1 := by
  have ht : D4.testLeg q.1 = D4.mainLeg q.1 := by simp [D4.testLeg,h.scalar hn]
  have hmax : (D4.mainLeg q.1).length - 1 ≤ MatJoint.common q.1 := by
    unfold MatJoint.common
    rw [ht,min_self]
    exact Nat.le_findGreatest le_rfl rfl
  apply le_antisymm (send_length q)
  unfold MatJoint.length sendLen
  rw [ht,if_neg hn]
  omega

theorem role_length (h : Supported x w q) :
    MatJoint.length q.1 ≤ sendLen q + outLen q := by
  by_cases hm : q.1.ch = .mat
  · have hh := h.overlap hm
    unfold MatJoint.length sendLen outLen
    rw [if_pos hm,if_pos hm]
    omega
  exact (scalar_degree h hm).symm.trans_le (Nat.le_add_right _ _)

theorem send_capped (h : Supported x w q) (hn : q.1.ch ≠ .fore) :
    TimeGeo.Capped x w q.1.pos (sendLen q) (sendPath x q) := by
  unfold sendLen sendPath
  split
  · exact h.test (by assumption)
  · exact h.main hn

theorem recv_capped (h : Supported x w q) (hz : z.valid q) :
    TimeGeo.Capped x w q.1.pos z.depth (z.recv x w q) := by
  by_cases hf : q.1.ch = .fore
  · have he : z.depth = 0 := by
      have hl := h.fore hf
      cases z <;> simp [Socket.valid,Socket.depth,hf,hl,D4.mainLeg] at hz ⊢
      exact hz
    rw [Socket.recv,if_pos hf,he]
    exact TimeGeo.point (x := x) (w := w) ⟨q.1.pos,h.pos⟩
  rw [Socket.recv,if_neg hf]
  cases z with
  | main n => exact (h.main hf).take hz
  | shift e => exact (h.main hf).take (Nat.zero_le _)
  | test n =>
    have ht := h.test hz.1
    have he := ht.2.1
    rw [List.length_dropLast] at he
    have hk := ht.take hz.2
    have hn := hz.2
    rw [List.dropLast_eq_take,List.take_take,min_eq_left (by omega)] at hk
    exact hk

variable {Λ Γ : Type} [Fintype Λ] [Fintype Γ]
    {μ : Λ → ℝ} {ν : Γ → ℝ}
    {p : Λ → Fin x.t} {r : Γ → Fin x.t}
    {u : Λ → D4.Inc d} {v : Γ → D4.Inc d}
    {K : ℝ} {D R : ℕ}

theorem send_arms (hμ : ∀ i, 0 ≤ μ i)
    (hs : ∀ i, 0 < μ i → Supported x w (u i) ∧ (u i).1.ch ≠ .fore ∧
      (u i).1.pos = (p i).val ∧ sendLen (u i) = R)
    (hext : HExt d K (fun i => sendPath x (u i)) μ) :
    TimeGeo.Arms x w K R p μ (fun i => sendPath x (u i)) := by
  refine ⟨hμ,?_,hext⟩
  intro i hi
  obtain ⟨h,hn,hp,hl⟩ := hs i hi
  have hk := send_capped h hn
  rw [hp,hl] at hk
  exact hk

theorem recv_arms (hν : ∀ j, 0 ≤ ν j)
    (hr : ∀ j, 0 < ν j → Supported x w (v j) ∧ z.valid (v j) ∧ (v j).1.pos = (r j).val)
    (hext : HExt d K (fun j => z.recv x w (v j)) ν) :
    TimeGeo.Arms x w K z.depth r ν (fun j => z.recv x w (v j)) := by
  refine ⟨hν,?_,hext⟩
  intro j hj
  obtain ⟨h,hz,hr'⟩ := hr j hj
  have hk := recv_capped h hz
  rw [hr'] at hk
  exact hk

/-- One fixed port of a weighted diagram. The two extension estimates
refer to the displayed sending and receiving prefixes. -/
theorem socket_arc {A : Λ → Γ → ℝ} (hμ : ∀ i, 0 ≤ μ i) (hν : ∀ j, 0 ≤ ν j)
    (hs : ∀ i, 0 < μ i → Supported x w (u i) ∧ (u i).1.ch ≠ .fore ∧
      (u i).1.pos = (p i).val ∧ sendLen (u i) = R)
    (hr : ∀ j, 0 < ν j → Supported x w (v j) ∧ z.valid (v j) ∧ (v j).1.pos = (r j).val)
    (hext : HExt d K (fun i => sendPath x (u i)) μ)
    (hext' : HExt d K (fun j => z.recv x w (v j)) ν)
    (hA : ∀ i j, A i j ≠ 0 → 0 < μ i ∧ 0 < ν j ∧ A i j ≤ 1 ∧ z.touch x w D (u i) (v j)) :
    TimeGeo.Arc x w D K R z.depth p r μ ν A := by
  have ha := send_arms hμ hs hext
  have hb := recv_arms hν hr hext'
  cases z with
  | shift e =>
    refine .sh ha (shiftMap x.t e) hν hb.piv ?_ rfl
    intro i j hn
    obtain ⟨hi,hj,hle,k,hk,he,hh⟩ := hA i j hn
    rw [(hr j hj).2.2] at he
    rw [(hs i hi).2.2.1] at hh
    rw [shiftMap_exact hk he]
    exact ⟨hi,hj,hle,hk,hh⟩
  | main n | test n =>
    refine .un ha hb ?_
    intro i j hn
    obtain ⟨hi,hj,hle,hh⟩ := hA i j hn
    refine ⟨hi,hj,hle,?_⟩
    rw [← (hs i hi).2.2.1,← (hr j hj).2.2]
    exact hh

theorem ext_prefix {A B : Λ → List x.V} (hμ : ∀ i, 0 ≤ μ i)
    (he : HExt d K B μ) (hp : ∀ i, 0 < μ i → A i <+: B i) :
    HExt d K A μ := by
  intro Q n hn
  refine le_trans ?_ (he Q n hn)
  rw [sum_filter,sum_filter]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : 0 < μ i
  · split
    · next h => rw [if_pos (h.trans (hp i hi))]
    · split <;> first | exact hi.le | exact le_rfl
  · simp [le_antisymm (not_lt.mp hi) (hμ i)]

def recvFull (x : Instc d) (w : Word d x.t) (q : D4.Inc d) (z : Socket) :=
  if q.1.ch = .fore then [bareVtx x.P w q.1.pos] else MatJoint.arm x z.side q

theorem recv_full_ext (hν : ∀ j, 0 ≤ ν j)
    (he : HExt d K (fun j => recvFull x w (v j) z) ν) :
    HExt d K (fun j => z.recv x w (v j)) ν := by
  refine ext_prefix hν he ?_
  intro j _
  simp only [recvFull,Socket.recv]
  split
  · exact List.prefix_refl _
  · exact List.take_prefix _ _

theorem send_full_ext (hμ : ∀ i, 0 ≤ μ i)
    (he : HExt d K (fun i => MatJoint.arm x (sendSide (u i)) (u i)) μ) :
    HExt d K (fun i => sendPath x (u i)) μ :=
  ext_prefix hμ he (fun i _ => send_prefix x (u i))

/-- A uniform menu for all arcs into a role of fixed geometric length
and fixed local width. The two signs of a zero displacement coincide. -/
def sockets (M W : ℕ) : Finset Socket :=
  ((range (M+1)).image Socket.main ∪ (range (M+1)).image Socket.test) ∪
  ((range (W+1)).image (fun n : ℕ => Socket.shift n) ∪
   (range (W+1)).image (fun n : ℕ => Socket.shift (-(n:ℤ))))

theorem sockets_card (M W : ℕ) : (sockets M W).card ≤ 2*(M+W+2) := by
  unfold sockets
  refine (card_union_le _ _).trans ?_
  refine (add_le_add (card_union_le _ _) (card_union_le _ _)).trans ?_
  refine (add_le_add (add_le_add card_image_le card_image_le)
    (add_le_add card_image_le card_image_le)).trans ?_
  simp only [card_range]
  omega

theorem mem_sockets {v : ReqRole.Atom d x.t} (hz : z.valid q) (hl : z.localAt v) :
    z ∈ sockets (MatJoint.length q.1) (v.span + stretchWidth v + 1) := by
  have hs := socket_length hz
  cases z with
  | main n => exact mem_union_left _ (mem_union_left _
      (mem_image.mpr ⟨n,mem_range.mpr (Nat.lt_succ_of_le hs),rfl⟩))
  | test n => exact mem_union_left _ (mem_union_right _
      (mem_image.mpr ⟨n,mem_range.mpr (Nat.lt_succ_of_le hs),rfl⟩))
  | shift e =>
    refine mem_union_right _ ?_
    have hn := mem_range.mpr (Nat.lt_succ_of_le hl.2)
    by_cases hp : 0 ≤ e
    · exact mem_union_left _ (mem_image.mpr ⟨e.natAbs,hn,congrArg Socket.shift (by omega)⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨e.natAbs,hn,congrArg Socket.shift (by omega)⟩)

/-- The bit records the scalar declaration type, stretch or set. -/
def typedSockets (X : ℕ) : Finset (Socket × Bool) :=
  sockets X X ×ˢ (univ : Finset Bool)

theorem typedSockets_card {X : ℕ} (hX : 1 ≤ X) : (typedSockets X).card ≤ 16 * X := by
  rw [typedSockets,card_product,card_univ,Fintype.card_bool]
  have hc := sockets_card X X
  omega

theorem typedSockets_mem {v : ReqRole.Atom d x.t} {X : ℕ}
    (hm : MatJoint.length q.1 ≤ X) (hw : v.span + stretchWidth v + 1 ≤ X)
    (hz : z.valid q) (hl : z.localAt v) (bit : Bool) :
    (z,bit) ∈ typedSockets X := by
  unfold typedSockets
  refine mem_product.mpr ⟨?_,mem_univ _⟩
  have hm' := range_mono (Nat.succ_le_succ hm)
  have hw' := range_mono (Nat.succ_le_succ hw)
  refine (show sockets (MatJoint.length q.1) (v.span + stretchWidth v + 1) ⊆ sockets X X from ?_)
    (mem_sockets hz hl)
  unfold sockets
  exact union_subset_union (union_subset_union (image_subset_image hm') (image_subset_image hm'))
    (union_subset_union (image_subset_image hw') (image_subset_image hw'))

end Arc

/-- For a primary use its pad size. A secondary only needs its own span.
The extra window depends solely on the current row. -/
def anchorRadius (L : Plan d) (v : Atom d t) (q : D4.Inc d) :=
  (v.hdr.map fun h => (padIv L.block.g h.first h.last).card).getD v.span +
    q.1.suppWin.card

theorem anchor_card {X : ℕ} (hX : 1 ≤ X) : (Icc (-(X:ℤ)) X).card ≤ 3 * X := by
  rw [Int.card_Icc]
  omega

theorem anchor_dist (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {idx : P21.Path.Index d x.t} (hpl : (idx,c) ∈ P21.Occurrence.placed L p x w)
    (hc : c ∈ D8.placements L p x w) (hi : I ∈ c)
    (hu : u ∈ ReqRole.atoms (canonPart L p I)) (hq : u.row = some q)
    {i : Fin (x.t+1)} (hit : i ∈ ReqRole.g L u) :
    ((i.val:ℤ) - q.1.pos).natAbs ≤ anchorRadius L u q := by
  unfold ReqRole.g at hit
  have hsub := (mem_filter.mp hit).2
  unfold anchorRadius
  rcases mem_union.mp hsub with hp|hw
  · obtain ⟨hlo,hhi⟩ := role_location hr hg hc hi hu hq
    obtain ⟨r,hr',rfl⟩ := row_of_atom hu hq
    have hh := (inPad_of_placed hr hg hpl hi).pos_sub r.1
      (List.of_mem_zip (List.mem_of_mem_drop hr' : r ∈ D4.rows I.recd)).1
    rcases mem_atoms.mp hu with rfl | ⟨_,_,rfl⟩
    · change i.val ∈ padIv L.block.g I.recd.base.first I.recd.base.last at hp
      change r.1.pos ∈ padIv L.block.g I.recd.base.first I.recd.base.last at hh
      refine le_trans ?_ (Nat.le_add_right _ _)
      change ((i.val:ℤ) - r.1.pos).natAbs ≤
        (padIv L.block.g I.recd.base.first I.recd.base.last).card
      rw [padIv,Nat.card_Icc]
      obtain ⟨hp₁,hp₂⟩ := mem_Icc.mp hp
      obtain ⟨hh₁,hh₂⟩ := mem_Icc.mp hh
      omega
    · change i.val ∈ ({I.recd.base.tmark} : Finset ℕ) at hp
      have he := mem_singleton.mp hp
      change I.recd.base.tmark ≤ r.1.pos at hlo
      change r.1.pos ≤ I.recd.base.tmark + I.recd.base.term.span at hhi
      refine le_trans ?_ (Nat.le_add_right _ _)
      change ((i.val:ℤ) - r.1.pos).natAbs ≤ I.recd.base.term.span
      omega
  · rw [hq] at hw
    change i.val ∈ q.1.suppWin at hw
    refine le_trans ?_ (Nat.le_add_left _ _)
    unfold RowD.suppWin at hw ⊢
    cases ha : q.1.alt with
    | none => simp [ha] at hw
    | some a =>
      rcases a with ⟨n,b⟩
      rw [ha] at hw
      obtain ⟨hl,hu'⟩ := mem_Icc.mp hw
      change ((i.val:ℤ) - q.1.pos).natAbs ≤ (Icc (q.1.pos + 1) (q.1.pos + n)).card
      rw [Nat.card_Icc]
      omega

section Block
open P16K2Skeptic.DartCX
variable {m : ℕ}

structure Route (L : Plan d) (x : Instc d) (w : Word d x.t)
    (a b : Atom d x.t) (q y : D4.Inc d) (z : Socket) : Prop where
  source : q.1.ch = .mat ∨ D4.demand q.1
  valid : z.valid y
  width : z.localAt b
  touch : z.touch x w (L.block.Dc+1) q y
  matrix : q.1.ch = .mat → y.1.ch = .mat ∧ q.2.wd ≠ y.2.wd ∧
    z = .main (outLen y) ∧ MatJoint.length q.1 ≤ sendLen q + outLen q
  named : D4.demand q.1 → q.2.nm ≠ none →
    z.depth ≤ L.block.S9 * (sendLen q + L.block.K9)
  same : a.mark = b.mark → ∃ e, z = .shift e

/-- The root of a forecast path carries no geometric length. -/
theorem fore_zero (hs : Supported x w q) (hf : q.1.ch = .fore) :
    MatJoint.length q.1 = 0 := by
  rw [← scalar_degree hs (by rw [hf]; decide)]
  simp [sendLen,hf,hs.fore hf,D4.mainLeg]

/-- Depth comparisons for the ring clause of the pinned G5 bound.
The stem can enter a matrix ring at a strict prefix. -/
theorem ring_depths {k : ℕ} {r : Fin (k+1)} {π : Fin (k+1) → Fin (k+1)}
    {a : Fin (k+1) → Atom d x.t} {q : Fin (k+1) → D4.Inc d}
    {z : Fin (k+1) → Socket}
    (hπ : ∀ i, r ≤ i → r ≤ π i)
    (hs : ∀ i, Supported x w (q i))
    (he : ∀ i, Route L x w (a i) (a (π i)) (q i) (q (π i)) (z i))
    (hstem : ∀ i, i < r → D4.demand (q i).1)
    (hring : (∀ i, r ≤ i → D4.demand (q i).1) ∨
      (r.val < k ∧ ∀ i, r ≤ i → (q i).1.ch = .mat)) :
    (∀ i, sendLen (q i) ≤ MatJoint.length (q i).1) ∧
    (∀ i, (z i).depth ≤ MatJoint.length (q (π i)).1) ∧
    (∀ i, i < r → sendLen (q i) = MatJoint.length (q i).1) ∧
    (∀ i, r ≤ i → outLen (q (π i)) ≤ (z i).depth) ∧
    (∀ i, r ≤ i → MatJoint.length (q i).1 ≤ sendLen (q i) + outLen (q i)) ∧
    (r = Fin.last k → sendLen (q r) = MatJoint.length (q r).1) := by
  have hn (i) (h : D4.demand (q i).1) : (q i).1.ch ≠ .mat := by
    intro hm
    simp [D4.demand,hm] at h
  refine ⟨fun i => send_length _,fun i => socket_length (he i).valid,
    fun i hi => scalar_degree (hs i) (hn i (hstem i hi)),?_,
    fun i _ => role_length (hs i),?_⟩
  · intro i hi
    rcases hring with h|⟨_,h⟩
    · rw [outLen,if_neg (hn _ (h _ (hπ i hi)))]
      exact Nat.zero_le _
    · rw [((he i).matrix (h i hi)).2.2.1]
      exact le_rfl
  · intro hl
    rcases hring with h|⟨hlt,_⟩
    · exact scalar_degree (hs r) (hn r (h r le_rfl))
    · rw [hl] at hlt
      exact (Nat.lt_irrefl k hlt).elim

theorem core_supported {x : Instc d} {w : Word d x.t} {q : D4.Inc d}
    (h : Supported x w q) : Supported x w (ReqRole.core q) :=
  ⟨h.pos,h.chan,h.fore,h.main,h.test,h.overlap,h.scalar⟩

theorem core_route {L : Plan d} {x : Instc d} {w : Word d x.t} {a b : Atom d x.t}
    {q y : D4.Inc d} {z : Socket} (h : Route L x w a b q y z) :
    Route L x w a b (ReqRole.core q) (ReqRole.core y) z := by
  refine ⟨h.source,?_,h.width,?_,h.matrix,h.named,h.same⟩
  · cases z <;> exact h.valid
  · cases z <;> exact h.touch

theorem live_part {P : CanonPart d t → ℝ} {E : P7.Entry d → CanonPart d t → ℝ}
    {γ : CanonComp d t} (hp : compWeight P E γ ≠ 0)
    {I : CanonPart d t} (hi : I ∈ γ.image Prod.fst) : P I ≠ 0 := by
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
  unfold compWeight at hp
  have hn := (prod_ne_zero_iff.mp hp) u hu
  unfold nodeWeight at hn
  exact left_ne_zero_of_mul hn

variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (p : Par) (x : Instc d) (w : Word d x.t)
    (η : D6.Sample (plan hd Q ε h) p x)
    (hx : OK (plan hd Q ε h).K ε p x) (hw : x.P.live w)
    {γ : CanonComp d x.t} {a b : Atom d x.t} {q y : D4.Inc d}
local notation "L₀" => (plan hd Q ε h)
local notation "C₀" => (D8.placements L₀ p x w)
local notation "G₀" => (ReqSelf.goodSelf hd Q ε h p x w η)
local notation "W₀" => (ReqRead.partW hd Q ε h p x w η)
include hx hw

theorem encoded_supported (hγ : G₀ γ) {c : D7.Cover L₀ p x} {v : ℂ} {H : Fin (x.t+1) → ℝ}
    {E : P7.Entry d → CanonPart d x.t → ℝ} (hp : compWeight (W₀ c v H) E γ ≠ 0)
    (ha : a ∈ encode γ) (hq : a.row = some q) : Supported x w q := by
  obtain ⟨j,idx,hpl,hj⟩ := real_rep hd Q ε h x w η hx hw hγ
  unfold encode at ha
  rw [← hj] at ha
  obtain ⟨I,hi,hai⟩ := ungroup ha
  have hi' : canonPart L₀ p I ∈ γ.image Prod.fst := by
    rw [← hj]
    exact List.mem_toFinset.mpr (List.mem_map_of_mem hi)
  exact role_supported hd Q ε h p x w η v c H hx.1 (x.P.sdl_bareLive_of_live w hw)
    (List.get_mem C₀ j.1) hi (live_part hp hi') hai hq

theorem encoded_anchor (hγ : G₀ γ) (ha : a ∈ encode γ) (hq : a.row = some q)
    {i : Fin (x.t+1)} (hit : i ∈ ReqRole.g L₀ a) {j : Fin x.t} (hj : j.val = q.1.pos)
    {X : ℕ} (hX : anchorRadius L₀ a q ≤ X) :
    ∃ e ∈ Icc (-(X:ℤ)) X, shiftMap x.t e j = i.val := by
  obtain ⟨l,idx,hpl,hl⟩ := real_rep hd Q ε h x w η hx hw hγ
  unfold encode at ha
  rw [← hl] at ha
  obtain ⟨I,hi,hai⟩ := ungroup ha
  have hdist := (anchor_dist hx.1 (P16K.P1.g_two hd Q ε h) hpl
    (List.get_mem C₀ l.1) hi hai hq hit).trans hX
  refine ⟨(i.val:ℤ) - q.1.pos,mem_Icc.mpr ⟨by omega,by omega⟩,?_⟩
  exact shiftMap_exact (Nat.le_of_lt_succ i.isLt) (by omega)

theorem encoded_socket (hγ : G₀ γ) (ha : a ∈ encode γ) (hb : b ∈ encode γ)
    (he : sends a b) (hq : a.row = some q) (hy : b.row = some y) :
    ∃ z, Route L₀ x w a b q y z := by
  obtain ⟨j,idx,hpl,hj⟩ := real_rep hd Q ε h x w η hx hw hγ
  unfold encode at ha hb
  rw [← hj] at ha hb
  obtain ⟨I,hi,hai⟩ := ungroup ha
  obtain ⟨J,hj',hbj⟩ := ungroup hb
  have hc := List.get_mem C₀ j.1
  have hg := P16K.P1.g_two hd Q ε h
  have hdc : 1 ≤ (L₀).block.Dc := Nat.succ_le_succ (Nat.zero_le _)
  have hw' := x.P.sdl_bareLive_of_live w hw
  have hsrc := sends_short hc hi hai he hq
  by_cases hm : a.mark = b.mark
  · have hdec := ReqLayout.decorated hd Q ε h p x w hx j
    have hwd : q.2.wd = y.2.wd := by
      obtain ⟨r,hr,rfl⟩ := row_of_atom hai hq
      obtain ⟨s,hs,rfl⟩ := row_of_atom hbj hy
      exact (back_fields hdec hi hr).2.trans (((mark_eq hai).symm.trans
        (hm.trans (mark_eq hbj))).trans (back_fields hdec hj' hs).2.symm)
    obtain ⟨hdem,hprim,k,hk,hlo,hhi,hsh⟩ := role_same_shift hd hx.1 hg hdc hw' hc
      hi hj' hai hbj he hq hy hwd
    have hn : q.1.ch ≠ .mat := by
      intro hmat
      simp [D4.demand,hmat] at hdem
    obtain ⟨hmk,hend⟩ := role_location hx.1 hg hc hj' hbj hy
    refine ⟨.shift ((k:ℤ) - y.1.pos),hsrc,trivial,⟨?_,?_⟩,⟨k,hk,by omega,?_⟩,
      fun hh => (hn hh).elim,fun _ _ => Nat.zero_le _,fun _ => ⟨_,rfl⟩⟩
    · rw [hprim]
      simp [primary]
    · omega
    · rw [sendPath,if_neg hn]
      exact hsh
  obtain ⟨z,hv,hl,ht,hmat,hg9⟩ := role_socket hd hx.1 hg hdc hw' hc hi hj'
    hai hbj he hq hy
  exact ⟨z,hsrc,hv,hl,ht,hmat,hg9,fun hs => (hm hs).elim⟩

theorem matrix_incoming (hγ : G₀ γ) {B : Finset (Atom d x.t)}
    (hB : Cluster.Closed adj (encode γ) B) (ha : a ∈ B)
    (hq : a.row = some q) (hm : q.1.ch = .mat) :
    ∃! b, b ∈ B ∧ sends b a ∧ ∃ y, b.row = some y ∧ y.1.ch = .mat ∧
      Route L₀ x w b a y q (.main (outLen q)) := by
  obtain ⟨z,⟨hz,hs,y,hy,hm'⟩,hu⟩ := matrix_recv_block hd Q ε h p x w η hx hw
    hγ hB ha hq hm
  obtain ⟨s,hroute⟩ := encoded_socket hd Q ε h p x w η hx hw hγ (hB.1 hz) (hB.1 ha) hs hy hq
  have hs' := (hroute.matrix hm').2.2.1
  subst s
  refine ⟨z,⟨hz,hs,y,hy,hm',hroute⟩,?_⟩
  rintro b ⟨hb,hba,f,hf,hfm,_⟩
  exact hu b ⟨hb,hba,f,hf,hfm⟩


theorem scalar_off_matrix (hγ : G₀ γ) {B : Finset (Atom d x.t)}
    (hB : Cluster.Closed adj (encode γ) B) (ha : a ∈ B)
    (hq : a.row = some q) (hs : Supported x w q)
    (hn : ∀ b ∈ B, sends b a → ∀ y, b.row = some y → y.1.ch ≠ .mat) :
    sendLen q = MatJoint.length q.1 := by
  apply scalar_degree hs
  intro hm
  obtain ⟨b,⟨hb,hba,y,hy,hm',_⟩,_⟩ := matrix_incoming hd Q ε h p x w η hx hw hγ hB ha hq hm
  exact hn b hb hba y hy hm'
end Block


end CritFPTAS.CA1V2J.P16.P16K3.ReqLand
