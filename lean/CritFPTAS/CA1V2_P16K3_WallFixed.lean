import CritFPTAS.CA1V2_P16_alt_agy_Replay
import CritFPTAS.CA1V2_P16_alt_agy_W2Blocks
import CritFPTAS.CA1V2_P22K_A2_2b2_cx_Trace

/-! Local sources and fixed spans of a grouped block. Exterior support
is separated from the block by more than the gap parameter. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqWall
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D2 D4
open private P4.Has P4.Apart P4.region P4.loc P4.Account P4.accounts P4.Account.cover
  P4.Slices P4.Slices.cover P4.Slices.sep P4.Slices.ord P4.grouped_slices
  P4.grouped_gaps P4.has_loc P4.piece_bounds P4.piece_gap P4.compare_spans
  from CritFPTAS.CA1V2_P4
open private P16.altAgy.restrict_mem P16.altAgy.layer_fixed
  from CritFPTAS.CA1V2_P16_alt_agy_Replay
open private P5.layer_blockers from CritFPTAS.CA1V2_P5
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4096

variable {d : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {a a' : Replay d x.t} {bs bs' : List (Block d)} {b b' : Block d}

private theorem support_layout (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (ha : a ∈ finals L p x (permanents x.P w)) (hbs : bs ∈ group L.block.g a a.work []) :
    (bs.map Block.span).Pairwise (P4.Apart L.block.g) ∧
      ∀ i ∈ support p.R a.src, P4.Has (bs.map Block.span) i := by
  change a ∈ P3.layer L p x w (rounds L p x (permanents x.P w)) at ha
  have hi := (P3.layer_valid p x L w hr hg ha).1
  have hacc := P4.accounts hd p x L w hr hg ha
  obtain ⟨hs,_⟩ := P4.grouped_slices (by omega : 1 ≤ L.block.g) hi
    (P21.Gap.bounded hr hg ha) hacc (ws := []) (xs := a.work)
    (by simp) (by simp) (P3.separated hi.gap hi.lohi) hbs
  refine ⟨P4.grouped_gaps (P4.Slices.sep hs),?_⟩
  intro i h
  obtain ⟨y,hy,hi'⟩ := P4.has_loc.mp (P4.Slices.cover hs i h (P4.Account.cover hacc i h))
  obtain ⟨B,hB,hy⟩ := List.mem_flatMap.mp hy
  have ho (u) (hu : u ∈ B.work) := P4.Slices.ord hs u (List.mem_flatMap.mpr ⟨B,hB,hu⟩)
  obtain ⟨hl,hr⟩ := P4.piece_bounds (P4.piece_gap (P4.Slices.sep hs) hB) ho hy
  exact ⟨_,List.mem_map_of_mem hB,mem_Icc.mpr
    ⟨hl.trans (mem_Icc.mp hi').1,(mem_Icc.mp hi').2.trans hr⟩⟩

theorem source_inside (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (ha : a ∈ finals L p x (permanents x.P w)) (hbs : bs ∈ group L.block.g a a.work [])
    (hb : b ∈ bs) :
    let r := restrictTo L.block.g p.R a b
    r.src ∈ sources d x.t ∧ support p.R r.src ⊆ Icc b.span.1 b.span.2 := by
  obtain ⟨hp,hc⟩ := support_layout hd hr hg ha hbs
  change a ∈ P3.layer L p x w (rounds L p x (permanents x.P w)) at ha
  have hs : a.src ∈ sources d x.t := (P3.layer_reach p x L w ha).1
  refine ⟨P16.altAgy.restrict_mem hs b.span,?_⟩
  intro i hi
  exact ((P7.Shuffle.support_restrict hs (by omega : 1 ≤ L.block.g) hp hc
    (List.mem_map_of_mem hb) i).mp hi).2

theorem fixed_local (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (ha : a ∈ finals L p x (permanents x.P w)) (hbs : bs ∈ group L.block.g a a.work [])
    (hb : b ∈ bs) :
    let r := restrictTo L.block.g p.R a b
    let P := insert 0 (insert x.t (permanents x.P w))
    let U := support p.R r.src
    r.fixed = (fixedSpans L.block.g x.t P U).filter
      (fun z => enclosed b.span z && !decide (Disjoint U (Icc z.1 z.2))) := by
  obtain ⟨hp,hc⟩ := support_layout hd hr hg ha hbs
  change a ∈ P3.layer L p x w (rounds L p x (permanents x.P w)) at ha
  have hs : a.src ∈ sources d x.t := (P3.layer_reach p x L w ha).1
  let P := insert 0 (insert x.t (permanents x.P w))
  let U := support p.R (restrictSource a.src b.span)
  let V := support p.R a.src \ U
  let f (z : D2.Span) := enclosed b.span z && !decide (Disjoint U (Icc z.1 z.2))
  have hB : b.span ∈ bs.map Block.span := List.mem_map_of_mem hb
  have hu (i : ℕ) : i ∈ U ↔ i ∈ support p.R a.src ∧ i ∈ Icc b.span.1 b.span.2 :=
    P7.Shuffle.support_restrict hs (by omega : 1 ≤ L.block.g) hp hc hB i
  have he : support p.R a.src = U ∪ V := by
    ext i
    simp only [V,mem_union,mem_sdiff,hu]
    tauto
  have hv (i : ℕ) (hi : i ∈ V) : i + L.block.g < b.span.1 ∨ b.span.2 + L.block.g < i := by
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hi
    obtain ⟨z,hz,hiz⟩ := hc i hm
    rcases P4.compare_spans hp hz hB with he | h | h
    · rw [he] at hiz
      exact (hn ((hu i).mpr ⟨hm,hiz⟩)).elim
    · exact .inl (lt_of_le_of_lt (Nat.add_le_add_right (mem_Icc.mp hiz).2 _) h)
    · exact .inr (h.trans_le (mem_Icc.mp hiz).1)
  change a.fixed.filter f = (fixedSpans L.block.g x.t P U).filter f
  rw [P16.altAgy.layer_fixed ha,he]
  exact P22.K.A22.Back.fixed_local P b (by omega : 1 ≤ L.block.g)
    (P3.support_bound (R := p.R) (P16.altAgy.restrict_mem hs b.span))
    (fun i hi => P3.support_bound (R := p.R) hs i (mem_sdiff.mp hi).1) hv f
    (fun _ h => (Bool.and_eq_true _ _ |>.mp h).1)

theorem fixed_eq (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (ha : a ∈ finals L p x (permanents x.P w)) (hbs : bs ∈ group L.block.g a a.work [])
    (hb : b ∈ bs)
    (ha' : a' ∈ finals L p x (permanents x.P w)) (hbs' : bs' ∈ group L.block.g a' a'.work [])
    (hb' : b' ∈ bs') (hspan : b.span = b'.span)
    (hsrc : (restrictTo L.block.g p.R a b).src = (restrictTo L.block.g p.R a' b').src) :
    (restrictTo L.block.g p.R a b).fixed = (restrictTo L.block.g p.R a' b').fixed := by
  rw [fixed_local hd hr hg ha hbs hb,fixed_local hd hr hg ha' hbs' hb',hsrc,hspan]


private theorem outer_blockers (ha : a ∈ finals L p x (permanents x.P w)) :
    D4.blockers a = insert 0 (insert x.t (permanents x.P w)) := by
  change a ∈ P3.layer L p x w (rounds L p x (permanents x.P w)) at ha
  exact P5.layer_blockers p x L w ha

theorem blockers_eq (ha : a ∈ finals L p x (permanents x.P w))
    (ha' : a' ∈ finals L p x (permanents x.P w)) (hspan : b.span = b'.span) :
    D4.blockers (restrictTo L.block.g p.R a b) = D4.blockers (restrictTo L.block.g p.R a' b') := by
  rw [P7.blockers_restrict,P7.blockers_restrict,outer_blockers ha,outer_blockers ha',hspan]

theorem boundary_eq (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (ha : a ∈ finals L p x (permanents x.P w)) (hbs : bs ∈ group L.block.g a a.work [])
    (hb : b ∈ bs)
    (ha' : a' ∈ finals L p x (permanents x.P w)) (hbs' : bs' ∈ group L.block.g a' a'.work [])
    (hb' : b' ∈ bs') (hspan : b.span = b'.span)
    (hsrc : (restrictTo L.block.g p.R a b).src = (restrictTo L.block.g p.R a' b').src) :
    (restrictTo L.block.g p.R a b).boundary = (restrictTo L.block.g p.R a' b').boundary := by
  change D4.boundary L.block.g (D4.blockers a) b.span (restrictTo L.block.g p.R a b).fixed x.t =
    D4.boundary L.block.g (D4.blockers a') b'.span (restrictTo L.block.g p.R a' b').fixed x.t
  rw [fixed_eq hd hr hg ha hbs hb ha' hbs' hb' hspan hsrc,outer_blockers ha,outer_blockers ha',hspan]


section Faces

open P7.Shuffle (face face_eq)
open SC.Phi.N.lemmaB_inj_aux (focus_spec)
open private P3.Cut.focus_of from CritFPTAS.CA1V2_P3_Cuts
open private P16.altAgy.W2.trace_move_eq_of_stepRel from CritFPTAS.CA1V2_P16_alt_agy_W2Blocks

private def forget (x : Item d) := ((face x).map Item.wd).getD (.ob 0 0 [])

private theorem focus_forget {xs a b : List (Item d)} {l r : Item d} {u : WWord d}
    (hx : SC.Phi.focus xs = some (a,l,u,r,b)) :
    SC.Phi.focus (xs.map forget) = some (a.map forget,forget l,u,forget r,b.map forget) := by
  obtain ⟨he,hu,ht⟩ := focus_spec hx
  rw [he,List.map_append,List.map_cons,List.map_cons,List.map_cons]
  apply P3.Cut.focus_of hu
  intro z hz
  change z ∈ (r :: b).map forget at hz
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
  have h := ht y hy
  cases y <;> exact h

theorem focus_faces {xs ys a b a' b' : List (Item d)} {l l' r r' : Item d} {u u' : WWord d}
    (hx : SC.Phi.focus xs = some (a,l,u,r,b)) (hy : SC.Phi.focus ys = some (a',l',u',r',b'))
    (he : xs.map face = ys.map face) :
    u = u' ∧ face l = face l' ∧ face r = face r' ∧ a.map face = a'.map face ∧
      b.map face = b'.map face := by
  have hf : xs.map forget = ys.map forget := by
    have hm := congrArg (List.map (fun x : Option (WWord d) => (x.map Item.wd).getD (.ob 0 0 []))) he
    rw [List.map_map,List.map_map] at hm
    exact hm
  have h := focus_forget hy
  rw [← hf,focus_forget hx] at h
  simp only [Option.some.injEq,Prod.mk.injEq] at h
  have hface (x : Item d) : face (forget x) = face x := by cases x <;> rfl
  have hmap (l : List (Item d)) : (l.map forget).map face = l.map face := by
    simp only [List.map_map, Function.comp_def,hface]
  obtain ⟨ha,hl,hu,hr,hb⟩ := h
  exact ⟨hu,by rw [← hface l,hl,hface],by rw [← hface r,hr,hface],
    by rw [← hmap a,ha,hmap],by rw [← hmap b,hb,hmap]⟩

theorem trace_move {q q' : D3.Move d}
    (hw : q.word = q'.word) (he : q.events = q'.events)
    (hl : face q.left = face q'.left) (hr : face q.right = face q'.right)
    (hf : face q.result = face q'.result) (T : ReplayScale.Trace d) : T.move q = T.move q' := by
  refine Classical.byContradiction fun hn => hn ?_
  have hs : P21.altAgy.StepRel q q' :=
    ⟨hw.symm,he.symm,fun _ _ => by rw [← face_eq,← face_eq,hl],
      fun _ _ => by rw [← face_eq,← face_eq,hr],fun _ => by rw [← face_eq,← face_eq,hf]⟩
  exact P16.altAgy.W2.trace_move_eq_of_stepRel T (z₁ := (q,0)) (z₂ := (q,0)) rfl
    (P21.altAgy.StepRel.refl q) hs

end Faces

end CritFPTAS.CA1V2J.P16.P16K3.ReqWall
end
