import CritFPTAS.CA1V2_P16K3_WallAnchor
import CritFPTAS.CA1V2_P16K3_WallBase
import CritFPTAS.CA1V2_P16K3_WallScript
import CritFPTAS.CA1V2_P16K3_WallStretch
import CritFPTAS.CA1V2_P16K3_WallDegreeLocal
import CritFPTAS.CA1V2_P16K3_WallSpanLocal

/-! Counting distinct wall frames, before selecting the stopping rows. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqWall
open Finset AH SCB25 ReadoutAsm CA2 SC.Phi SC.Words P16 altAgy altAgy.W2 ReqRole
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 4096

variable {d t : ℕ}

def start (a : Atom d t) : ℕ := (a.hdr.map Header.first).getD a.mark
def finish (a : Atom d t) : ℕ := (a.hdr.map Header.last).getD a.mark
def pivots (a : Atom d t) : List ℕ :=
  ((a.hdr.map Header.work).getD [] |>.dropLast |> SC.Phi.words).map (fun u => u.st.cdPiv.getD 0)

def anchor (P : Finset ℕ) (a : Atom d t) : ℕ :=
  let U := P ∩ Icc a.mark (finish a)
  if h : U.Nonempty then U.min' h else a.mark

def gap (I : Part d t) := I.recd.base.tmark - I.recd.base.strPiv.head?.getD I.recd.base.tmark

def template (L : Plan d) (p : Par) (z : Code d t) (v : Replay d t) : Atom d t :=
  ⟨z.mark,z.hi+1-z.mark,none,some ⟨z.src,v.work,keys v.steps,ReplayScale.spans L p v,
      z.slot,z.lo,z.hi,.wall,[]⟩⟩

def OfPart (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (a : Atom d x.t) (I : Part d x.t) : Prop :=
  (∃ c ∈ D8.placements L p x w, I ∈ c) ∧
  a = primary (canonPart L p I) ∧ I.recd.base.tkind = .wall

def Represents (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (z : Code d x.t) (f : Atom d x.t) : Prop :=
  ∃ r ∈ finals L p x (permanents x.P w), ∃ bs ∈ D4.group L.block.g r r.work [],
  ∃ b ∈ bs, (∃ u, b.terminal = .ob z.mark z.hi u) ∧
    b.span = (z.lo,z.hi) ∧ Script L.block.g p.R r b z.es ∧
    (D4.restrictTo L.block.g p.R r b).src = z.src ∧
    f = template L p z (D4.restrictTo L.block.g p.R r b)

def AtProfile (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (k T G : ℕ) (a : Atom d x.t) : Prop :=
  ∃ I, OfPart L p x w a I ∧ degTotal I.intrinsic = k ∧ WallRun.time I.hist = T ∧ gap I = G

variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
    {a : Atom d x.t} {I : Part d x.t} {k T G π : ℕ}

theorem of_actual (ha : Actual L p x w a) (hw : Wall a) : ∃ I, OfPart L p x w a I := by
  obtain ⟨c,hc,I,hi,ha,hk,_⟩ := witness ha hw
  exact ⟨I,⟨c,hc,hi⟩,ha,hk⟩

theorem Represents.unique (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {z : Code d x.t} {f f' : Atom d x.t} (h : Represents L p x w z f)
    (h' : Represents L p x w z f') : f = f' := by
  obtain ⟨r,ha,bs,hbs,b,hb,⟨u,ht⟩,hs,hsc,hsrc,rfl⟩ := h
  obtain ⟨r',ha',cs,hcs,c,hc,⟨u',ht'⟩,hs',hsc',hsrc',rfl⟩ := h'
  obtain ⟨hw,hk,hp⟩ := recover hd hr hg ha hbs hb ht hsc ha' hcs hc ht' hsc'
    (hs.trans hs'.symm) (hsrc.trans hsrc'.symm)
  unfold template
  rw [hw,hk,hp]

theorem OfPart.data (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (h : OfPart L p x w a I) :
    a.row = none ∧ a.mark = I.recd.base.tmark ∧ start a = I.recd.base.first ∧
    finish a = I.recd.base.last ∧ front a = ReqLayout.front I ∧
    pivots a = I.recd.base.strPiv ∧
    1 ≤ degTotal I.intrinsic ∧ I.recd.base.strPiv.length ≤ 2 * degTotal I.intrinsic ∧
    anchor (permanents x.P w) a ∈ permanents x.P w ∧
    a.mark ≤ anchor (permanents x.P w) a ∧ anchor (permanents x.P w) a ≤ finish a := by
  obtain ⟨⟨c,hc,hi⟩,rfl,hk⟩ := h
  obtain ⟨hdec,r,ha,bs,hbs,b,hb,hist,_⟩ := block_of_placed hc hi
  have hp := (ReqLayout.front_spec hdec hi).2.1
  have hpos := WallDegreeLocal.part_pos hd hr hg hc hi
  refine ⟨(row_empty hdec hi (primary_mem _)).mpr hk,rfl,rfl,rfl,rfl,hp.symm,
    hpos,?_,?_⟩
  · obtain ⟨_,_,_,ht⟩ := is_obstacle hdec hi hk
    rw [hist,P7K.S3w.restrict_terminal] at ht
    rw [hp,ReqLayout.pivots,List.length_map,Spread.part_degree hc hi,hist,P7K.S3w.restrict_stretch]
    exact stretch_le hd hr hg ha hbs hb ht
  · obtain ⟨_,_,π,hπ,h₁,h₂⟩ := permanent hd hr hg hc hi hk
    let U := permanents x.P w ∩ Icc I.recd.base.tmark I.recd.base.last
    have hu : U.Nonempty := ⟨π,mem_inter.mpr ⟨hπ,mem_Icc.mpr ⟨h₁,h₂⟩⟩⟩
    have hm := mem_inter.mp (min'_mem U hu)
    have hmin : anchor (permanents x.P w) (primary (canonPart L p I)) = U.min' hu :=
      dif_pos hu
    rw [hmin]
    exact ⟨hm.1,mem_Icc.mp hm.2⟩

theorem OfPart.code (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (h : OfPart L p x w a I) :
    ∃ z, Represents L p x w z (frame a) ∧
      Fits L.block.g p.R (anchor (permanents x.P w) a)
        (degTotal I.intrinsic) (WallRun.time I.hist) (gap I) z := by
  obtain ⟨hrow,_,_,_,_,_,hk,_,_,h₁,h₂⟩ := h.data hd hr hg
  obtain ⟨⟨c,hc,hi⟩,rfl,hwall⟩ := h
  obtain ⟨hdec,r,ha,bs,hbs,b,hb,hist,hf,hl,_⟩ := block_of_placed hc hi
  obtain ⟨hlo,hmark,_⟩ := permanent hd hr hg hc hi hwall
  obtain ⟨j,e,u,ht⟩ := is_obstacle hdec hi hwall
  have hm := (ReqLayout.front_spec hdec hi).2.2.1
  have hbt := ht
  rw [hist,P7K.S3w.restrict_terminal] at hbt
  rw [ht] at hm
  have ht' : b.terminal = .ob I.recd.base.tmark I.recd.base.last u := by
    rw [hm,hl,D4.Block.span,hbt]
    rfl
  obtain ⟨es,hs⟩ := script_exists hd hr hg ha hbs hb
  obtain ⟨htape,hcore⟩ := hs.tapes
  obtain ⟨hsteps,hcost⟩ := potential hd hr hg ha hbs hb es htape
  obtain ⟨hmem,hsub⟩ := source_inside hd hr hg ha hbs hb
  rw [← hist] at htape hsteps hcost hmem hsub
  rw [← Spread.part_degree hc hi] at hsteps hcost
  have hlen : es.length = I.hist.steps.length := by
    simpa only [List.length_map] using congrArg List.length htape
  obtain ⟨m,⟨Q⟩⟩ := AH.exists_quadrature d
  have hwidth := Spread.part_width hd Q hr hg hc hi hk hsteps
  let z : Code d x.t := ⟨I.recd.base.first,I.recd.base.tmark,I.recd.base.last,
    I.recd.base.tslot,I.hist.src,es⟩
  refine ⟨z,⟨r,ha,bs,hbs,b,hb,⟨u,ht'⟩,Prod.ext hf.symm hl.symm,hs,
    congrArg Replay.src hist.symm,?_⟩,hlo,h₁,h₂,hwidth,hmem,?_,(Spread.part_degree hc hi).symm,
    hlen.le.trans hsteps,hcost,hcore⟩
  · rw [← hist]
    change Atom.mk I.recd.base.tmark I.recd.base.term.span
      (primary (canonPart L p I)).row (some ⟨I.hist.src,I.hist.work,keys I.hist.steps,
        ReplayScale.spans L p I.hist,I.recd.base.tslot,I.recd.base.first,I.recd.base.last,
        I.recd.base.tkind,[]⟩) = _
    rw [hrow,hwall,SC.Phi.Rec.span,hmark]
    rfl
  · change D2.support p.R I.hist.src ⊆ Icc I.recd.base.first I.recd.base.last
    rw [hf,hl]
    exact hsub

theorem frame_anchor (P : Finset ℕ) (a : Atom d t) : anchor P (frame a) = anchor P a := by
  refine Classical.byContradiction fun hn => hn ?_
  rcases a with ⟨_,_,_,_|u⟩ <;> rfl

theorem frames_at (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {s : ℝ} (hs : 0 < s) (A : Finset (Atom d x.t))
    (hA : ∀ a ∈ A, AtProfile L p x w k T G a)
    (hπ : ∀ a ∈ A, anchor (permanents x.P w) a = π) :
    ((A.image frame).card : ℝ) ≤ base d L.block.g s ^ k * Real.exp (s * (T + G) / 4) := by
  rcases A.eq_empty_or_nonempty with he | ⟨a,ha⟩
  · rw [he,image_empty,card_empty,Nat.cast_zero]
    exact mul_nonneg (pow_nonneg (zero_le_one.trans (base_one ..)) _) (Real.exp_pos _).le
  obtain ⟨I,hi,hk,_⟩ := hA a ha
  have hpos := (hi.data hd hr hg).2.2.2.2.2.2.1
  rw [hk] at hpos
  let U := A.image frame
  have hex (f : ↥U) : ∃ z, Represents L p x w z f.val ∧ Fits L.block.g p.R π k T G z := by
    obtain ⟨u,hu,he⟩ := mem_image.mp f.property
    obtain ⟨J,hj,hk',ht,hg'⟩ := hA u hu
    obtain ⟨z,hz,hf⟩ := hj.code hd hr hg
    rw [hπ u hu,hk',ht,hg'] at hf
    exact ⟨z,he ▸ hz,hf⟩
  choose code hcode hfits using hex
  let Z := univ.image code
  have hinj : Function.Injective code := by
    intro f g he
    exact Subtype.ext (Represents.unique hd hr hg (hcode f) (he.symm ▸ hcode g))
  have hcard : Z.card = U.card := by
    rw [show Z = univ.image code from rfl,card_image_of_injective _ hinj,card_univ,
      Fintype.card_coe]
  have hz (z : Code d x.t) (hz : z ∈ Z) : Fits L.block.g p.R π k T G z := by
    obtain ⟨f,_,rfl⟩ := mem_image.mp hz
    exact hfits f
  change (U.card : ℝ) ≤ _
  rw [← hcard]
  exact (menu hr (xi_pos hs) (xi_le_one s) (ratio_pos s) (ratio_lt hs) Z hz).trans
    (cap_le hs _ _ _ _ _ hpos)

theorem frames_bound (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {s : ℝ} (hs : 0 < s) (A : Finset (Atom d x.t))
    (hA : ∀ a ∈ A, AtProfile L p x w k T G a) :
    ((A.image frame).card : ℝ) ≤ (permanents x.P w).card *
      (base d L.block.g s ^ k * Real.exp (s * (T + G) / 4)) := by
  let P := permanents x.P w
  have hp (f : Atom d x.t) (hf : f ∈ A.image frame) : anchor P f ∈ P := by
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hf
    obtain ⟨J,hj,_⟩ := hA u hu
    rw [frame_anchor]
    exact (hj.data hd hr hg).2.2.2.2.2.2.2.2.1
  rw [← show ∑ _f ∈ A.image frame, (1 : ℝ) = (A.image frame).card by simp,
    ← sum_fiberwise_of_maps_to hp,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun π _ => ?_
  let U := A.filter fun a => anchor P a = π
  have hsub : (A.image frame).filter (fun f => anchor P f = π) ⊆ U.image frame := by
    intro f hf
    obtain ⟨hf,he⟩ := mem_filter.mp hf
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hf
    rw [frame_anchor] at he
    exact mem_image_of_mem _ (mem_filter.mpr ⟨ha,he⟩)
  rw [sum_const,nsmul_eq_mul,mul_one]
  exact le_trans (Nat.cast_le.mpr (card_le_card hsub))
    (frames_at hd hr hg hs U (fun u hu => hA u (mem_filter.mp hu).1)
      (fun u hu => (mem_filter.mp hu).2))

end CritFPTAS.CA1V2J.P16.P16K3.ReqWall
end
