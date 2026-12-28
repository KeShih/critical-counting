import CritFPTAS.CA1V2_P16K3_ReqRole
import CritFPTAS.CA1V2_P7_alt_agy_Geom

/-! Wall atoms, their permanent anchors and ordered prefixes. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqWall
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2 ReqRole
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

variable {d t m : ℕ}

def Wall (a : Atom d t) : Prop := ∃ u, a.hdr = some u ∧ u.kind = .wall

def Actual (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t) (a : Atom d x.t) : Prop :=
  ∃ c ∈ D8.placements L p x w, ∃ I ∈ c, a ∈ ReqRole.atoms (canonPart L p I)

def front (a : Atom d t) : List (D4.Inc d) := (a.hdr.map Header.front).getD []

def frame (a : Atom d t) : Atom d t :=
  { a with hdr := a.hdr.map fun u => {u with front := []} }

def refill (a : Atom d t) (l : List (D4.Inc d)) : Atom d t :=
  { a with hdr := a.hdr.map fun u => {u with front := l} }

theorem eq_of_frame {a b : Atom d t} (he : frame a = frame b) (hf : front a = front b) :
    a = b := by
  have h (z : Atom d t) : refill (frame z) (front z) = z := by
    rcases z with ⟨_,_,_,_|u⟩ <;> rfl
  exact Classical.byContradiction fun hn => hn <| (h a).symm.trans ((congrArg₂ refill he hf).trans (h b))

theorem inj_front {A : Finset (Atom d t)} {f : Atom d t}
    (hf : ∀ a ∈ A, frame a = f) : Set.InjOn front (A : Set (Atom d t)) :=
  fun a ha b hb e => eq_of_frame ((hf a ha).trans (hf b hb).symm) e

theorem primary_of_wall {u : CanonPart d t} {a : Atom d t} (ha : a ∈ ReqRole.atoms u) (hw : Wall a) :
    a = primary u ∧ u.core.recd.base.tkind = .wall := by
  rcases hw with ⟨v,hv,hk⟩
  rcases mem_atoms.mp ha with rfl | ⟨q,_,rfl⟩
  · have h : header u = v := Option.some.inj hv
    subst v
    exact ⟨rfl,hk⟩
  · contradiction

variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {a : Atom d x.t} {c : List (Part d x.t)} {I : Part d x.t}

theorem actual_of_mem (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε)
    (η : D6.Sample (plan hd Q ε h) p x) (hx : OK (plan hd Q ε h).K ε p x)
    (hw : x.P.live w) {γ : CanonComp d x.t} (hγ : ReqSelf.goodSelf hd Q ε h p x w η γ)
    (ha : a ∈ encode γ) : Actual (plan hd Q ε h) p x w a := by
  obtain ⟨j,idx,hpl,he⟩ := real_rep hd Q ε h x w η hx hw hγ
  unfold encode at ha
  rw [← he] at ha
  obtain ⟨u,hu,hau⟩ := mem_biUnion.mp ha
  obtain ⟨I,hi,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hu)
  exact ⟨_,List.get_mem _ j.1,I,hi,hau⟩

theorem witness (ha : Actual L p x w a) (hw : Wall a) :
    ∃ c ∈ D8.placements L p x w, ∃ I ∈ c, a = primary (canonPart L p I) ∧
      I.recd.base.tkind = .wall ∧ a.row = none ∧ front a = ReqLayout.front I := by
  obtain ⟨c,hc,I,hI,ha⟩ := ha
  obtain ⟨rfl,hk⟩ := primary_of_wall ha hw
  refine ⟨c,hc,I,hI,rfl,hk,?_,rfl⟩
  rw [← P21.Occurrence.placed_map] at hc
  obtain ⟨z,hpl,rfl⟩ := List.mem_map.mp hc
  have hd := ((P21.Occurrence.placed_mem L p x w).mp hpl).2.resolve_left (List.ne_nil_of_mem hI)
  exact (row_empty hd.1 hI ha).mpr hk

theorem block_of_placed (hc : c ∈ D8.placements L p x w) (hi : I ∈ c) :
    c ∈ D4.decorate L p x w (c.map Part.hist) ∧
    ∃ r ∈ finals L p x (permanents x.P w), ∃ bs ∈ D4.group L.block.g r r.work [],
      ∃ b ∈ bs, I.hist = D4.restrictTo L.block.g p.R r b ∧
        I.recd.base.first = b.span.1 ∧ I.recd.base.last = b.span.2 ∧
        I.recd.base.str = b.stretch.map WWord.toRec := by
  rw [← P21.Occurrence.placed_map] at hc
  obtain ⟨⟨idx,c'⟩,hpl,rfl⟩ := List.mem_map.mp hc
  obtain ⟨⟨hidx,hsp⟩,hco⟩ := (P21.Occurrence.placed_mem L p x w).mp hpl
  obtain ⟨bs,hbs,hlo⟩ := P21.Occurrence.layout_of_split (CA1V2J.P3.perm_bound x w) hidx hsp
  have hd := (hco.resolve_left (List.ne_nil_of_mem hi)).1
  have hm : I.hist ∈ c'.map Part.hist := List.mem_map_of_mem hi
  rw [hlo] at hm
  obtain ⟨b,hb,hist⟩ := List.mem_map.mp hm
  refine ⟨hd,_,P21.Slice.final_mem hidx,bs,hbs,b,hb,hist.symm,?_⟩
  rw [(ReqLayout.front_spec hd hi).2.2.2.1]
  let J := D4.skeleton p.R I.hist I.recd.base.tslot
  change J.first = b.span.1 ∧ J.last = b.span.2 ∧ J.str = b.stretch.map WWord.toRec
  simp only [J,IRec.first,IRec.last,D4.skeleton,← hist,P7K.S3w.restrict_stretch,
    P7K.S3w.restrict_terminal,D4.Block.span]
  cases b.stretch <;> cases b.terminal <;> exact ⟨rfl,rfl,trivial⟩

theorem is_obstacle {hs : List (Replay d x.t)} (hc : c ∈ D4.decorate L p x w hs)
    (hi : I ∈ c) (hk : I.recd.base.tkind = .wall) :
    ∃ j e z, D4.terminal I.hist = .ob j e z := by
  obtain ⟨b,hb,_⟩ := back_orig hc hi
  rw [(ReqScalar.row_parts hc hi).2.1] at hk
  unfold D4.terminalRows at hb
  cases ht : D4.terminal I.hist with
  | ob j e z => exact ⟨j,e,z,rfl⟩
  | wd u =>
    rw [ht] at hk hb
    cases he : u.st <;> simp [D4.kind,kindOf,he] at hk hb

theorem term_after {g t : ℕ} {b : D4.Block d} (h : P7K.S3w.BlockOK g t b) :
    b.span.1 ≤ b.terminal.lo := by
  refine Classical.byContradiction fun hn => hn ?_
  unfold D4.Block.span
  cases he : b.stretch with
  | nil => exact le_rfl
  | cons v vs =>
    have hv : Item.wd v ∈ b.work := by simp [D4.Block.work,he]
    have hw := h.ord _ hv
    have hp := h.gap
    rw [D4.Block.work,he,List.map_cons,List.cons_append] at hp
    exact le_trans hw ((Nat.le_add_right _ g).trans (List.pairwise_cons.mp hp |>.1
      b.terminal (by simp)).le)

theorem permanent (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hc : c ∈ D8.placements L p x w) (hi : I ∈ c) (hk : I.recd.base.tkind = .wall) :
    I.recd.base.first ≤ I.recd.base.tmark ∧ I.recd.base.term.s = I.recd.base.tmark ∧
    ∃ π ∈ permanents x.P w, I.recd.base.tmark ≤ π ∧ π ≤ I.recd.base.last := by
  obtain ⟨hdec,r,hr',bs,hbs,b,hb,hist,hf,hl,hstr⟩ := block_of_placed hc hi
  obtain ⟨j,e,z,ht⟩ := is_obstacle hdec hi hk
  have hm := (ReqLayout.front_spec hdec hi).2.2.1
  have hterm := (ReqScalar.row_parts hdec hi).2.2
  rw [ht] at hm hterm
  have hbt := ht
  rw [hist,P7K.S3w.restrict_terminal] at hbt
  have hs : I.recd.base.term.s = j := by rw [hterm]; rfl
  have he : I.recd.base.term.e = e := by rw [hterm]; rfl
  have hp := P7.altAgy.wallSlice4_of_block L p x w hd hr hg hr' hbs hb hbt hf hs he hstr
  have ho := term_after ((ReqLayout.final_blocks hd hr hg hr' hbs).1 b hb)
  rw [hbt] at ho
  rw [hf,hm]
  change b.span.1 ≤ j ∧ _ = j ∧ ∃ π ∈ _, j ≤ π ∧ _
  exact ⟨ho,hs,by rw [← hs]; exact hp.2.1⟩
end CritFPTAS.CA1V2J.P16.P16K3.ReqWall
end
