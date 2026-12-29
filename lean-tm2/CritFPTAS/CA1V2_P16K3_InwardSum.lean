import CritFPTAS.CA1V2_P16K3_Inward
import CritFPTAS.CA1V2_P16K3_MultiMove
import CritFPTAS.CA1V2_P16K3_Multi

/-! Equality of graded optional sums before and after moving the permanent
obstacle test outside the free-block enumeration. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Inward
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P21 P16
open Classical altAgy altAgy.W2 P16K P16K.P3acx P16K.V2CX
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
variable {d t m : ℕ}

section Match
variable {L : Plan d} {p : Par} {x : Instc d} {P : Finset ℕ} {w : Word d x.t}

structure BlockTransport (L : Plan d) (p : Par) (x : Instc d) (P : Finset ℕ) where
  split : ∀ bs, ClearList L P bs → (Slice.Grouped L p x P bs ≃ Bundle L p x bs)
  aligned : ∀ bs h (gi : Slice.Grouped L p x P bs),
    Aligned (Path.replayAt L p x P gi.val) (split bs h gi)

/-- The inverse projection keeps the whole placement and restores the single
shared tape. This identifies each occurrence even when two records agree. -/
def BlockTransport.Pairs (e : BlockTransport L p x P) (y : Occurrence.Tag d x.t) (z : Tag d x.t) : Prop :=
  ∃ (hb : ClearList L P z.1.1) (gi : Slice.Grouped L p x P z.1.1),
    gi.val = y.1 ∧ z.1.2 = paths (e.split z.1.1 hb gi) ∧
    z.2.map Part.hist = histList (e.split z.1.1 hb gi) ∧
    z.2.map (Transport.part (Path.replayAt L p x P gi.val)) = y.2

variable {e : BlockTransport L p x P} {y y' : Occurrence.Tag d x.t} {z z' : Tag d x.t}

theorem BlockTransport.Pairs.sites (h : e.Pairs y z) :
    List.Forall₂ (altAgy.PartEquiv L p x w) y.2 z.2 := by
  obtain ⟨hb,gi,_,_,hh,hp⟩ := h
  rw [← hp]
  exact ((e.aligned _ hb gi).restore (w := w) hh).2

theorem BlockTransport.Pairs.layout (h : e.Pairs y z) (w : Word d x.t) :
    Occurrence.Layout L p (Path.replayAt L p x P y.1) z.1.1 y.2 := by
  obtain ⟨hb,gi,hi,_,hh,hp⟩ := h
  rw [← hp,← hi]
  exact ((e.aligned _ hb gi).restore (w := w) hh).1

theorem BlockTransport.Pairs.left (h : e.Pairs y z) (h' : e.Pairs y' z) : y = y' := by
  obtain ⟨hb,gi,hi,hg,_,hp⟩ := h
  obtain ⟨hb',gi',hi',hg',_,hp'⟩ := h'
  have he : gi = gi' := (e.split _ hb).injective (paths_inj (hg.symm.trans hg'))
  subst gi'
  exact Prod.ext (hi.symm.trans hi') (hp.symm.trans hp')

theorem BlockTransport.Pairs.right (h : e.Pairs y z) (h' : e.Pairs y z') (w : Word d x.t) : z = z' := by
  have eq_of_move (a : Replay d x.t) {c c' : List (Part d x.t)}
      (he : c.map Part.hist = c'.map Part.hist)
      (hp : c.map (Transport.part a) = c'.map (Transport.part a)) : c = c' := by
    induction c generalizing c' with
    | nil => exact (List.map_eq_nil_iff.mp he.symm).symm
    | cons I c ih =>
      cases c' with
      | nil => contradiction
      | cons J c' =>
        obtain ⟨hI, hrest⟩ := List.cons.inj he
        obtain ⟨hIJ, hp'⟩ := List.cons.inj hp
        rw [ih hrest hp']
        congr 1
        have h := congrArg (fun K : Part d x.t => {K with hist := I.hist}) hIJ
        exact h.trans (show {Transport.part a J with hist := I.hist} = J by rw [hI]; rfl)
  have hb := layout_unique (h.layout w) (h'.layout w)
  rcases z with ⟨⟨bs,idxs⟩,c⟩
  rcases z' with ⟨⟨bs',idxs'⟩,c'⟩
  change bs = bs' at hb
  subst bs'
  obtain ⟨hb,gi,hi,hg,hh,hp⟩ := h
  obtain ⟨hb',gi',hi',hg',hh',hp'⟩ := h'
  have he : gi = gi' := Subtype.ext (hi.trans hi'.symm)
  subst gi'
  exact Prod.ext (Prod.ext rfl (hg.trans hg'.symm))
    (eq_of_move _ (hh.trans hh'.symm) (hp.trans hp'.symm))

end Match

section Tests
variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {c c' : List (Part d x.t)}

theorem clean_congr (hp : List.Forall₂ (altAgy.PartEquiv L p x w) c c') :
    Clean c ↔ Clean c' := by
  have he (G : IRec2 d → Prop) : (∃ I ∈ c, G I.recd) ↔ (∃ I ∈ c', G I.recd) := by
    constructor
    · rintro ⟨I,hI,hG⟩
      obtain ⟨J,hJ,h⟩ := W2.forall2_mem_left hp hI
      exact ⟨J,hJ,h.recd ▸ hG⟩
    · rintro ⟨J,hJ,hG⟩
      obtain ⟨I,hI,h⟩ := W2.forall2_mem_right hp hJ
      exact ⟨I,hI,h.recd.symm ▸ hG⟩
  unfold Clean
  exact not_congr (or_congr (he (fun r => ∃ q ∈ D4.rows r,
    (∃ g j, q.1.term = .u4E g j) ∨
    (D4.short q.1 = true ∧ (q.1.term = .u2lo ∨ ∃ j, q.1.term = .u2hi j))))
    (he (fun r => ∃ q ∈ D4.rows r, ∃ j, q.1.term = .n16E j)))

theorem recd_congr (hp : List.Forall₂ (altAgy.PartEquiv L p x w) c c') :
    c.map Part.recd = c'.map Part.recd := by
  induction hp with
  | nil => rfl
  | cons hi _ ih => rw [List.map_cons,List.map_cons,hi.recd,ih]

def Accepted (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (F : List (Part d x.t) → Prop) (g : A3 × ℕ) (v : List (Part d x.t)) : Prop :=
  compatible L p x w v ∧ isOpt L p x v ∧ CutConnected L v ∧ 2 ≤ v.length ∧ Clean v ∧
    F v ∧ (D8.uGrade v,D8.zGrade v) = g

variable {F : List (Part d x.t) → Prop} {g : A3 × ℕ}

theorem Accepted.transfer (hc : Accepted L p x w F g c)
    (hF : ∀ v v' : List (Part d x.t), v.map Part.recd = v'.map Part.recd → (F v ↔ F v'))
    (hp : List.Forall₂ (altAgy.PartEquiv L p x w) c c') (hw : compatible L p x w c') :
    Accepted L p x w F g c' := by
  obtain ⟨_,ho,hconn,hn,hcl,hfc,hg⟩ := hc
  exact ⟨hw,(isOpt_of_forall2_sites hp).mp ho, (cutConnected_of_forall2_sites hp).mp hconn,
    hp.length_eq ▸ hn, (clean_congr hp).mp hcl, (hF _ _ (recd_congr hp)).mp hfc,
    by rw [← listForall2_uGrade hp, ← listForall2_zGrade hp]; exact hg⟩

def target (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (F : List (Part d x.t) → Prop) (g : A3 × ℕ) : Finset (Tag d x.t) :=
  (universeW L p x w).filter fun z =>
    (∀ I ∈ z.2, D4.obstacles L.block (permanents x.P w) I.recd) ∧
    F z.2 ∧ (D8.uGrade z.2,D8.zGrade z.2) = g

theorem mem_target (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (z : Tag d x.t) :
    z ∈ target L p x w F g ↔ Auth L p x z ∧ ClearList L (permanents x.P w) z.1.1 ∧
      Accepted L p x w F g z.2 := by
  rw [target,mem_filter,mem_universe]
  constructor
  · rintro ⟨⟨ha,hp,_,_,_,hn,ho,hconn,hcl,hdec,hwf,hnar,hval⟩,hobs,hf,hg'⟩
    have hc : compatible L p x w z.2 :=
      Or.inr ⟨hdec,fun I hI => ⟨hwf I hI,hobs I hI⟩,hnar,hval⟩
    refine ⟨ha,?_,hc,ho,hconn,hn,hcl,hf,hg'⟩
    obtain ⟨gs,_,hh⟩ := ha
    exact clear_of_restrictions hg ho hc hconn.1 hp (of_histList (gs := gs) hh)
  · rintro ⟨ha,hb,hc,ho,hconn,hn,hcl,hf,hg'⟩
    have hk : ∀ B ∈ z.1.1, D4.kind B.terminal ≠ .wall := fun B hB => (hb.2 B hB).1
    obtain ⟨hclear,hlen⟩ := mem_universe_power L p x hd hr hg z ha hb.1 hk
    obtain ⟨hdec,hv,hnar,hval⟩ := hc.resolve_left hconn.1
    exact ⟨⟨ha,hb.1,hk,hclear,hlen,hn,ho,hconn,hcl,hdec,fun I hI => (hv I hI).1,hnar,hval⟩,
      fun I hI => (hv I hI).2,hf,hg'⟩

end Tests

section Sum
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d) (w : Word d x.t)
local notation "L₀" => (plan hd Q ε h)
local notation "P₀" => (permanents x.P w)
local notation "Γ" => (CutOptComp hd Q ε h p x w)

def startSet (F : List (Part d x.t) → Prop) (g : A3 × ℕ) : Finset Γ :=
  (Multi.cleanSet hd Q ε h p x w).filter fun c =>
    F c.1.1.2 ∧ Issue.grades hd Q ε h p x w c = g

theorem mem_startSet (F : List (Part d x.t) → Prop) (g : A3 × ℕ) (c : Γ) :
    c ∈ startSet hd Q ε h p x w F g ↔ Accepted L₀ p x w F g c.1.1.2 := by
  rw [startSet,mem_filter,Multi.cleanSet,mem_filter]
  constructor
  · rintro ⟨⟨hm,hc⟩,hf,hg⟩
    rw [Multi.correction_iff hd Q ε h p x w c hm] at hc
    exact ⟨((Occurrence.placed_mem L₀ p x w).mp c.1.2).2,
      c.2.1,c.2.2,(mem_filter.mp hm).2,hc,hf,hg⟩
  · rintro ⟨_,_,_,hn,hc,hf,hg⟩
    have hm : c ∈ multiOptComps hd Q ε h p x w := mem_filter.mpr ⟨mem_univ _,hn⟩
    exact ⟨⟨hm, fun h' => hc ((Multi.correction_iff hd Q ε h p x w c hm).mp h')⟩,hf,hg⟩

theorem to_target (e : BlockTransport L₀ p x P₀) (hr : 1 ≤ p.R)
    (F : List (Part d x.t) → Prop)
    (hF : ∀ v v' : List (Part d x.t), v.map Part.recd = v'.map Part.recd → (F v ↔ F v'))
    (g : A3 × ℕ) (c : Γ) (hc : c ∈ startSet hd Q ε h p x w F g) :
    ∃ z ∈ target L₀ p x w F g, e.Pairs c.1.1 z := by
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have ha := (mem_startSet hd Q ε h p x w F g c).mp hc
  obtain ⟨bs,gi,hi,hl⟩ := W2.placed_layout hd Q ε h p x w c.1
  obtain ⟨hpw,hord⟩ := W2.pairwise_of_grouped hd L₀ p x hr hg w gi
  have hb : ClearList L₀ P₀ bs := by
    refine clear_of_restrictions hg c.2.1 ha.1 c.2.2.1 hpw ?_
    intro B hB
    rw [show c.1.1.2.map Part.hist = _ from hl]
    exact ⟨Path.replayAt L₀ p x P₀ c.1.1.1,List.mem_map_of_mem hB⟩
  rw [← hi] at hl
  obtain ⟨v,hv,hh,hv'⟩ :=
    (e.aligned bs hb gi).lift (W2.nodup_of_pairwise_lt hpw hord) hl ha.1
  let gs := e.split bs hb gi
  let z : Tag d x.t := ((bs,paths gs),v)
  have hp : e.Pairs c.1.1 z := ⟨hb,gi,hi,rfl,hh,hv'⟩
  exact ⟨z, (mem_target hd hr hg z).mpr
    ⟨⟨gs,rfl,hh⟩,hb,ha.transfer hF (hp.sites (w := w)) hv⟩,hp⟩

theorem from_target (e : BlockTransport L₀ p x P₀) (hr : 1 ≤ p.R)
    (F : List (Part d x.t) → Prop)
    (hF : ∀ v v' : List (Part d x.t), v.map Part.recd = v'.map Part.recd → (F v ↔ F v'))
    (g : A3 × ℕ) (z : Tag d x.t) (hz : z ∈ target L₀ p x w F g) :
    ∃ c ∈ startSet hd Q ε h p x w F g, e.Pairs c.1.1 z := by
  have hg : 2 ≤ (L₀).block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  obtain ⟨⟨gs,hgs,hh⟩,hb,ha⟩ := (mem_target hd hr hg z).mp hz
  let gi := (e.split _ hb).symm gs
  have he : e.split _ hb gi = gs := (e.split _ hb).apply_symm_apply gs
  have hal : Aligned (Path.replayAt L₀ p x P₀ gi.val) gs := he ▸ e.aligned _ hb gi
  obtain ⟨hl,hf⟩ := hal.restore (w := w) hh
  let a := Path.replayAt L₀ p x P₀ gi.val
  let v := z.2.map (Transport.part a)
  have hv : compatible L₀ p x w v := Transport.compatible_map L₀ p x w a ha.1
  have hv' : Accepted L₀ p x w F g v :=
    ha.transfer hF (W2.forall2_symm hf fun _ _ h' => h'.symm) hv
  have hpl : (gi.val, v) ∈ Occurrence.placed L₀ p x w :=
    (Occurrence.placed_mem L₀ p x w).mpr
      ⟨⟨gi.property.1,Occurrence.split_of_compatible hd hr hg gi hl hv⟩,hv⟩
  let c : Γ := ⟨⟨(gi.val,v),hpl⟩,hv'.2.1,hv'.2.2.1⟩
  exact ⟨c,(mem_startSet hd Q ε h p x w F g c).mpr hv',
    hb,gi,rfl,by rw [he]; exact hgs,by rw [he]; exact hh,rfl⟩

end Sum

section Result
variable (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
  (p : Par) (x : Instc d)
local notation "L₀" => (plan hd Q ε h)

/-- Transfer the exact signed weight with both grades unchanged. The
selection predicate can test any feature of the simultaneous row records. -/
theorem sum_clean_grade (hx : OK (L₀).K ε p x) (w : Word d x.t) (hw : x.P.live w)
    (η : D6.Sample L₀ p x) (a : D7.Cover L₀ p x) (F : List (Part d x.t) → Prop)
    (hF : ∀ v v' : List (Part d x.t), v.map Part.recd = v'.map Part.recd → (F v ↔ F v'))
    (g : A3 × ℕ) :
    (∑ c ∈ (Multi.cleanSet hd Q ε h p x w).filter
      (fun c => F c.1.1.2 ∧ Issue.grades hd Q ε h p x w c = g),
      cutOptW hd Q ε h p x w η a 1 1 0 (firstOrder Q x.t) c) =
    ∑ z ∈ (universeW L₀ p x w).filter (fun z =>
      (∀ I ∈ z.2, D4.obstacles (L₀).block (permanents x.P w) I.recd) ∧
      F z.2 ∧ (D8.uGrade z.2,D8.zGrade z.2) = g),
      rawExact hd Q ε h p x w η a 1 1 0 (firstOrder Q x.t) z.2 := by
  let hs := peel hd Q ε h p x hx w hw (firstOrder Q x.t)
  let e : BlockTransport L₀ p x (permanents x.P w) :=
    ⟨fun bs hb => (hs bs hb).choose, fun bs hb => (hs bs hb).choose_spec⟩
  have hto := to_target hd Q ε h p x w e hx.1 F hF g
  have hfrom := from_target hd Q ε h p x w e hx.1 F hF g
  refine sum_bij (fun c hc => (hto c hc).choose)
    (fun c hc => (hto c hc).choose_spec.1) ?_ ?_ ?_
  · intro c hc c' hc' he
    have hm := (hto c hc).choose_spec.2
    rw [he] at hm
    exact Subtype.ext (Subtype.ext (hm.left (hto c' hc').choose_spec.2))
  · intro z hz
    obtain ⟨c,hc,hp⟩ := hfrom z hz
    exact ⟨c,hc,(hto c hc).choose_spec.2.right hp w⟩
  · intro c hc
    exact listForall2_rawExact hd Q ε h p x w η a 1 1 0 (firstOrder Q x.t)
      (hto c hc).choose_spec.2.sites

end Result
end CritFPTAS.CA1V2J.P16.P16K3.Inward
