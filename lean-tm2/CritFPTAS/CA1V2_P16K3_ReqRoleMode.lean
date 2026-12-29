import CritFPTAS.CA1V2_P16K3_ReqRoleExt
import CritFPTAS.CA1V2_P16K3_ReqSeries
import CritFPTAS.CA1V2_P16K3_ReqLandPorts

/-! Geometric modes of required roles. The series code retains the short
radius and the size of the alternative. Forecast keys are left in the
measure. The port and any translated anchor are chosen separately. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqRole
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 P16K2Skeptic.DartCX
open altAgy altAgy.W2
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 740000
set_option maxRecDepth 4096

variable {d t : ℕ}

structure Mode where
  code : ReqSeries.Code
  H : ℕ
  offset : ℕ
  R : ℕ
  T : ℕ
  a : ℕ
  ch : RowCh
  role : Option Role
  kind : Fin 3 × Fin 4
deriving DecidableEq

namespace Mode

def sendLen (M : Mode) := if M.ch = .mat then M.T - 1 else M.R

def outLen (M : Mode) := if M.ch = .mat then M.R else 0

def nm (M : Mode) (d wd : ℕ) : Option (TieName d) :=
  M.role.map fun r => ⟨[],wd,r,false⟩

def indices : ReqSeries.Code → ReqSeries.Legs
  | .inl (_,_,_,b) => b
  | .inr (_,b) => b

def m (M : Mode) := (indices M.code).1

def slotCode (M : Mode) : ReqRead.DemandCode := (M.kind,(indices M.code).2)

def Valid (p : ReqSeries.Rates) (M : Mode) : Prop :=
  let X := ReqSeries.X p M.code
  M.H < X ∧ M.offset < X ∧ M.R < X ∧ M.T < X ∧ M.a < X

private def channel : RowCh → Fin 5
  | .fore => 0
  | .stop => 1
  | .phys => 2
  | .aux => 3
  | .mat => 4

private def designation : Option Role → Fin 4
  | none => 0
  | some .p => 1
  | some .oA => 2
  | some .oB => 3

private abbrev Flags := Fin 5 × Fin 4 × Fin 3 × Fin 4

private def encode (M : Mode) : ℕ × ℕ × ℕ × ℕ × ℕ × Flags :=
  (M.H,M.offset,M.R,M.T,M.a,channel M.ch,designation M.role,M.kind)

theorem card (p : ReqSeries.Rates) (S : Finset Mode) (hv : ∀ M ∈ S, Valid p M)
    (b : ReqSeries.Code) :
    (S.filter fun M => M.code = b).card ≤ 240 * ReqSeries.X p b ^ 5 := by
  let X := ReqSeries.X p b
  let T := range X ×ˢ range X ×ˢ range X ×ˢ range X ×ˢ range X ×ˢ (univ : Finset Flags)
  have hch : Function.Injective channel := by
    intro u v
    cases u <;> cases v <;> decide
  have hro : Function.Injective designation := by
    intro u v
    cases u with
    | none =>
      cases v with
      | none => decide
      | some s => cases s <;> decide
    | some r =>
      cases v with
      | none => cases r <;> decide
      | some s => cases r <;> cases s <;> decide
  refine le_trans (b := T.card) (card_le_card_of_injOn encode ?_ ?_) ?_
  · intro M hM
    obtain ⟨hm,he⟩ := mem_filter.mp hM
    have h := hv M hm
    unfold Valid at h
    rw [he] at h
    change encode M ∈ T
    simpa only [T,encode,mem_product,mem_range,mem_univ,and_true] using h
  · intro M hM N hN e
    have hc := (mem_filter.mp hM).2.trans (mem_filter.mp hN).2.symm
    simp only [encode,Prod.mk.injEq] at e
    obtain ⟨hH,hu,hR,hT,ha,hc',hr,hk⟩ := e
    have hc'' := hch hc'
    have hr' := hro hr
    cases M
    cases N
    congr 1
  · simp only [T,Flags,card_product,card_range,card_univ,Fintype.card_prod,Fintype.card_fin,X]
    exact le_of_eq (by ring)

end Mode

/-- The full mode retains no terminal key of a forecast. -/
def mode (z : Atom d t) (q : D4.Inc d) (k l G : ℕ) : Mode :=
  let m := if q.1.ch = .fore then 0 else MatJoint.length q.1
  let c : ReqRead.DemandCode := if q.1.ch = .fore then ((0,0),0,0) else ReqRead.slotCode q
  let b := if z.hdr.isSome then ReqSeries.primary k l G m c.2.1 c.2.2
    else ReqSeries.secondary z.span m c.2.1 c.2.2
  ⟨b,z.span,q.1.pos - z.mark,(D4.mainLeg q.1).length - 1,
    (D4.testLeg q.1).length - 1,MatJoint.common q.1,q.1.ch,q.2.nm.map TieName.role,c.1⟩

variable {p : Par} {x : Instc d} {L : Plan d} {w : Word d x.t} {c : List (Part d x.t)}
    {I : Part d x.t} {z : Atom d x.t} {q : D4.Inc d} {k l G : ℕ}

theorem mode_primary (k l G : ℕ) (hz : z.hdr.isSome) (hf : q.1.ch ≠ .fore) :
    (mode z q k l G).code = ReqSeries.primary k l G (MatJoint.length q.1)
      (ReqRead.slotCode q).2.1 (ReqRead.slotCode q).2.2 := by
  simp only [mode,hz,if_true,if_neg hf]

theorem mode_secondary (k l G : ℕ) (hz : z.hdr = none) (hf : q.1.ch ≠ .fore) :
    (mode z q k l G).code = ReqSeries.secondary z.span (MatJoint.length q.1)
      (ReqRead.slotCode q).2.1 (ReqRead.slotCode q).2.2 := by
  simp [mode,hz,hf]

theorem mode_fore (k l G : ℕ) (z : Atom d x.t) (hf : q.1.ch = .fore) :
    (mode z q k l G).code = if z.hdr.isSome then ReqSeries.primary k l G 0 0 0
      else ReqSeries.secondary z.span 0 0 0 := by
  simp only [mode,if_pos hf]

structure Mode.Shape (M : Mode) (L : Plan d) (x : Instc d) (w : Word d x.t) (q : D4.Inc d) : Prop where
  ch : q.1.ch = M.ch
  main : (D4.mainLeg q.1).length - 1 = M.R
  test : (D4.testLeg q.1).length - 1 = M.T
  common : MatJoint.common q.1 = M.a
  length : MatJoint.length q.1 = M.m
  slotCode : q.1.ch ≠ .fore → ReqRead.slotCode q = M.slotCode
  slot : ∃ s, core q ∈ D4.atSlot L x w (q.1.pos-M.offset) q.1.pos (M.nm d (q.1.pos-M.offset)) s
  nm : q.2.nm = M.nm d (q.1.pos-M.offset)
  wd : q.2.wd = q.1.pos-M.offset
  send : ReqLand.sendLen q = M.sendLen
  out : ReqLand.outLen q = M.outLen

private theorem mode_name (k l G : ℕ)
    (hc : c ∈ D8.placements L p x w) (hi : I ∈ c)
    (hz : z ∈ atoms (canonPart L p I)) (hq : z.row = some q) :
    q.2.nm = (mode z q k l G).nm d z.mark := by
  have hdec := ((of_decide_eq_true (List.mem_filter.mp hc).2).resolve_left
    (List.ne_nil_of_mem hi)).1
  obtain ⟨r,hr,rfl⟩ := row_of_atom hz hq
  have hn : r.2.nm ∈ names (D4.terminal I.hist) := by
    rw [← back_names hdec hi]
    exact List.mem_map_of_mem (f := fun r : D4.Inc d => r.2.nm) hr
  have hm := (mark_eq hz).trans (ReqLayout.front_spec hdec hi).2.2.1
  change (r.2.nm.map fun n => {n with desc := []}) =
    ((r.2.nm.map fun n => {n with desc := []}).map TieName.role).map
      (fun x => (⟨[],z.mark,x,false⟩ : TieName d))
  rw [hm]
  cases h : D4.terminal I.hist with
  | ob => simp [h,names] at hn
  | wd u =>
    cases hs : u.st <;> simp [h,names,hs] at hn
    all_goals
      simp only [D4.mark,hs,WSt.cdPiv]
      first | (rw [hn] <;> rfl) | (rcases hn with hn|hn <;> rw [hn] <;> rfl)

theorem mode_shape (k l G : ℕ)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hc : c ∈ D8.placements L p x w) (hi : I ∈ c)
    (hz : z ∈ atoms (canonPart L p I)) (hq : z.row = some q)
    (hs : ReqLand.Supported x w q) :
    (mode z q k l G).Shape L x w (core q) := by
  obtain ⟨hw,s,hslot⟩ := core_role_slot hc hi hz hq
  have hnm := mode_name k l G hc hi hz hq
  have hpos := (ReqLand.role_location hr hg hc hi hz hq).1
  have he : q.1.pos - (mode z q k l G).offset = z.mark := by
    change q.1.pos - (q.1.pos - z.mark) = z.mark
    omega
  refine ⟨rfl,rfl,rfl,rfl,?_,?_,?_,?_,?_,rfl,rfl⟩
  · change MatJoint.length q.1 = _
    by_cases hf : q.1.ch = .fore
    · have hzero := ReqLand.fore_zero hs hf
      cases hz' : z.hdr <;>
        simp [mode,hf,hzero,Mode.m,Mode.indices,hz',ReqSeries.primary,ReqSeries.secondary]
    · cases hz' : z.hdr <;>
        simp [mode,hf,Mode.m,Mode.indices,hz',ReqSeries.primary,ReqSeries.secondary]
  · intro hf
    change q.1.ch ≠ .fore at hf
    change ReqRead.slotCode q = _
    cases hz' : z.hdr <;>
      simp [mode,hf,Mode.slotCode,Mode.indices,hz',ReqSeries.primary,ReqSeries.secondary]
  · refine ⟨s,?_⟩
    change core q ∈ D4.atSlot L x w (q.1.pos - (mode z q k l G).offset) q.1.pos
      ((mode z q k l G).nm d (q.1.pos - (mode z q k l G).offset)) s
    rw [he,← hnm,← hw]
    exact hslot
  · exact hnm.trans (congrArg ((mode z q k l G).nm d) he.symm)
  · exact hw.trans he.symm

theorem mode_shape_clip (k l G : ℕ)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hc : c ∈ D8.placements L p x w) (hi : I ∈ c)
    (hz : z ∈ atoms (canonPart L p I)) (hq : z.row = some q)
    (hs : ReqLand.Supported x w q) :
    (mode z q k l G).Shape L x w q := by
  have h := mode_shape k l G hr hg hc hi hz hq hs
  exact ⟨h.ch,h.main,h.test,h.common,h.length,h.slotCode,h.slot,h.nm,h.wd,h.send,h.out⟩

def Mode.pad (P : ReqSeries.Rates) (M : Mode) :=
  match M.code with
  | .inl (n,l,G,_) => ReqSeries.pad P (n+1) l G
  | .inr (H,_) => H

theorem Mode.size_eq (P : ReqSeries.Rates) (M : Mode) :
    ReqSeries.X P M.code =
    1 + M.pad P + 2 * M.m + M.slotCode.2.1 + M.slotCode.2.2 := by
  unfold Mode.pad Mode.m Mode.slotCode
  cases M.code <;> rfl

theorem mode_valid (P : ReqSeries.Rates) (k l G : ℕ)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hc : c ∈ D8.placements L p x w) (hi : I ∈ c)
    (hz : z ∈ atoms (canonPart L p I)) (hq : z.row = some q)
    (hs : ReqLand.Supported x w q) (hH : z.hdr.isSome → z.span ≤ P.K*k + l) :
    (mode z q k l G).Valid P := by
  let M := mode z q k l G
  have lo : M.H ≤ M.pad P := by
    change z.span ≤ _
    by_cases h : z.hdr.isSome
    · have h₁ := hH h
      have h₂ := Nat.mul_le_mul_left P.K (show k ≤ k-1+1 by omega)
      simp only [M,mode,Mode.pad,h,if_true,ReqSeries.primary,ReqSeries.pad]
      omega
    · simp only [M,mode,Mode.pad,if_neg h,ReqSeries.secondary,le_refl]
  have hu : M.offset ≤ M.H := by
    change q.1.pos - z.mark ≤ z.span
    have hx := (ReqLand.role_location hr hg hc hi hz hq).2
    omega
  have hm : MatJoint.length q.1 = M.m := (mode_shape_clip k l G hr hg hc hi hz hq hs).length
  obtain ⟨ha,hb⟩ := ReqLand.leg_limits q
  have hR : M.R ≤ M.m := ha.trans_eq hm
  have hT : M.T ≤ M.m := hb.trans_eq hm
  have hA : M.a ≤ min M.R M.T := Nat.findGreatest_le _
  change Mode.Valid P M
  simp only [Mode.Valid,Mode.size_eq]
  omega

private theorem slot_fore_alt {j wd : ℕ} {name : Option (TieName d)} {s : Fin d}
    (hq : q ∈ D4.atSlot L x w wd j name s) (hf : q.1.ch = .fore) :
    q.1.alt = none := by
  obtain ⟨ℓ,hℓ,t,ht,rfl⟩ := P7K.S1.mem_atSlot hq
  obtain ⟨v,hv,ht⟩ := List.mem_flatMap.mp ht
  obtain ⟨_,_,_,rfl⟩ := P7K.S2w.terms_form ht
  obtain ⟨a,rfl,h⟩ := P7K.S1.mem_alternatives hv
  change a = none
  rcases h with he|⟨_,hs,_⟩
  · exact he.trans (P7K.S1.label_props hℓ).2.1
  · change ℓ.ch = .fore at hf
    simp [D4.short,hf] at hs

theorem Mode.Shape.win {M : Mode} (h : M.Shape L x w q) :
    q.1.suppWin.card ≤ M.slotCode.2.1 := by
  by_cases hf : q.1.ch = .fore
  · obtain ⟨s,hs⟩ := h.slot
    have he : q.1.alt = none := slot_fore_alt (q := core q) hs hf
    simp [RowD.suppWin,he]
  rw [← h.slotCode hf]
  cases he : q.1.alt <;> simp [ReqRead.slotCode,RowD.suppWin,he,Nat.card_Icc]

theorem Mode.Shape.width {M : Mode} (h : M.Shape L x w q) (P : ReqSeries.Rates)
    (z : Atom d x.t) (hw : z.span + ReqLand.stretchWidth z ≤ M.pad P)
    (ha : (z.hdr.map fun a => (padIv L.block.g a.first a.last).card).getD z.span ≤ M.pad P) :
    MatJoint.length q.1 ≤ ReqSeries.X P M.code ∧
      z.span + ReqLand.stretchWidth z + 1 ≤ ReqSeries.X P M.code ∧
      ReqLand.anchorRadius L z q ≤ ReqSeries.X P M.code := by
  have hg := h.win
  rw [h.length,Mode.size_eq,ReqLand.anchorRadius]
  omega

theorem mode_width (P : ReqSeries.Rates) (k l G : ℕ)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hc : c ∈ D8.placements L p x w) (hi : I ∈ c)
    (hz : z ∈ atoms (canonPart L p I)) (hq : z.row = some q)
    (hs : ReqLand.Supported x w q) (hH : z.hdr.isSome → z.span ≤ P.K*k + l)
    (hG : z.hdr.isSome → I.recd.base.Gst = G)
    (hP : z.hdr.isSome → (I.recd.base.pad L.block.toV1).card ≤ ReqSeries.pad P k l G) :
    let X := ReqSeries.X P (mode z q k l G).code
    MatJoint.length q.1 ≤ X ∧ z.span + ReqLand.stretchWidth z + 1 ≤ X ∧
      ReqLand.anchorRadius L z q ≤ X := by
  have hdec := ((of_decide_eq_true (List.mem_filter.mp hc).2).resolve_left
    (List.ne_nil_of_mem hi)).1
  have hd (hu : z.hdr.isSome) : ReqSeries.pad P k l G ≤ (mode z q k l G).pad P := by
    have hh := Nat.mul_le_mul_left P.K (show k ≤ k-1+1 by omega)
    simp only [mode,Mode.pad,ReqSeries.primary,hu,if_true,ReqSeries.pad]
    omega
  apply (mode_shape_clip k l G hr hg hc hi hz hq hs).width P z
  · rcases mem_atoms.mp hz with rfl|⟨r,_,rfl⟩
    · refine le_trans ?_ (hd rfl)
      rw [ReqLand.primary_width hdec hi,hG rfl]
      have hh := hH rfl
      unfold ReqSeries.pad
      omega
    · exact Nat.le_refl _
  · rcases mem_atoms.mp hz with rfl|⟨r,_,rfl⟩
    · exact (hP rfl).trans (hd rfl)
    · exact Nat.le_refl _

end CritFPTAS.CA1V2J.P16.P16K3.ReqRole
end
