import CritFPTAS.CA1V2_P16K3_WallPath
import CritFPTAS.CA1V2_P16K3_WallVisible

/-! A chronological script of a single grouped wall. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqWall
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D3 D4 P3 P7.Shuffle
open SC.Phi.N SC.Phi.N.lemmaB_inj_aux P16 ReplayScale
open private P4.Has P4.region P4.Apart P4.accounts from CritFPTAS.CA1V2_P4
open private P16.altAgy.quadrature_nonempty from CritFPTAS.CA1V2_P16_alt_agy_Replay
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {d g t R : ℕ} {b : Block d} {a : Replay d t}

def initialWork (g R : ℕ) (v : Replay d t) :=
  (D2.beginReplay g R (D4.blockers v) v.src).work

def Script (g R : ℕ) (a : Replay d t) (b : Block d) (es : List (List (Ev d))) : Prop :=
  let v := D4.restrictTo g R a b
  ∃ ys, Tracks b a.work ys ∧ Walk g b (initialWork g R v) v.steps es ys (kept b a)

theorem Script.tapes {es : List (List (Ev d))} (h : Script g R a b es) :
    es.map (fun E => E.flatMap eventTape) = (D4.restrictTo g R a b).steps.map D4.events ∧
    ∀ E ∈ es, ∃ l u z, E ∈ coreEvs g l u z := by
  obtain ⟨_,_,hr⟩ := h
  exact hr.tapes

variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {bs : List (Block d)} {r : Replay d x.t}

theorem script_layer (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hsep : (bs.map Block.span).Pairwise (P4.Apart L.block.g)) (hb : b ∈ bs)
    {n : ℕ} (ha : r ∈ layer L p x w n) (hc : Covers bs r) :
    ∃ es, Script L.block.g p.R r b es := by
  induction n generalizing r with
  | zero =>
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
    refine ⟨[],_,init_tracks hd hr hg hsep hb hs hc,?_⟩
    unfold start
    rw [kept_begin]
    exact Walk.start
  | succ n ih =>
    have hn := P7.Stretch.bounds_layer hr hg ha
    rw [layer_succ] at ha
    obtain ⟨a,hprev,ha'⟩ := List.mem_flatMap.mp ha
    clear ha
    unfold reduce at ha'
    split at ha'
    · obtain ⟨⟨u,i⟩,he,rfl⟩ := List.mem_map.mp ha'
      have hi := List.mem_zipIdx_iff_getElem?.mp he
      have hm : u ∈ moves L.block.g a.work := List.mem_of_getElem? hi
      have hv := (layer_valid p x L w hr hg hprev).1
      have hh := swept_span (a := a) hd hg hv hm
      obtain ⟨hc',hu⟩ := Covers.preimage hd hg hv (P4.accounts hd p x L w hr hg hprev)
        (P7.Stretch.bounds_layer hr hg hprev) hn hm hc
      obtain ⟨es,ys,hy,hw⟩ := ih hprev hc'
      have hg' : 1 ≤ L.block.g := by omega
      have heq := visible_result hg' hsep hb hh hc
      let P := permanents x.P w
      let S := insert 0 (insert x.t P)
      let v := D4.restrictTo L.block.g p.R a b
      let v' := D4.restrictTo L.block.g p.R (D3.advance L.block.g P a u i) b
      have he : v'.steps = v.steps ++ (if swept b u then [u.record L.block.g S i] else []) := by
        change (a.steps ++ [u.record L.block.g S i]).filter (fun z => D4.inside b.span z.origin) = _
        rw [List.filter_append,List.filter_cons,List.filter_nil]
        rfl
      have ht := kept_step hd hg hv hm hsep hb hu P i
      by_cases hs : swept b u = true
      · rw [if_pos hs] at heq he ht
        have hi' := hull_inside hg' hsep hb hh hu hs
        obtain ⟨q,hq,hcor,hy'⟩ := hy.take hd hg S i hv hm hs hi' heq
        obtain ⟨pre,l,z,post,hf,hl,hz,_,_⟩ := hy.focus hm hs
        obtain ⟨q',hq',_,hp,hp',h₁,h₂,_⟩ := move_at_focus hd hg S i hv hm hi' hf hl hz
        have hqeq : q' = q := Option.some.inj (hq'.symm.trans hq)
        subst q'
        have hlink : Link L.block.g b ys (u.record L.block.g S i) u q :=
          ⟨⟨_,hv,hm⟩,⟨rfl,P7.record_events ..⟩,hq,hcor,l,z,by rw [hp,hp']; exact hf,h₁,h₂⟩
        refine ⟨es ++ [u.events],q.work,hy',?_⟩
        change Walk L.block.g b (initialWork L.block.g p.R v) v'.steps _ _ (kept b (advance L.block.g P a u i))
        rw [he,ht]
        exact hw.take hlink
      · rw [if_neg hs] at heq he ht
        refine ⟨es,ys,hy.skip hm (visible_skip hg' hsep hb hh hu hs hv hm) heq,?_⟩
        change Walk L.block.g b (initialWork L.block.g p.R v) v'.steps _ _ (kept b (advance L.block.g P a u i))
        rw [he,ht,List.append_nil,Set.union_empty]
        exact hw
    · obtain rfl := List.mem_singleton.mp ha'
      exact ih hprev hc

theorem script_exists (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (ha : r ∈ finals L p x (permanents x.P w)) (hbs : bs ∈ group L.block.g r r.work [])
    (hb : b ∈ bs) : ∃ es, Script L.block.g p.R r b es := by
  obtain ⟨m,⟨Q⟩⟩ := AH.exists_quadrature d
  obtain ⟨j⟩ := P16.altAgy.quadrature_nonempty Q
  let ρ : Fin x.t → Fin m := fun _ => j
  obtain ⟨l,_,he,_⟩ := P7.local_replay Q hd L p x _ (D3.draw w ρ) r ha
  have hal := allocate hd hr hg Q ρ ha he hbs
  have hc := hal.covers_work hd hr hg ha hbs
  have ha' : r ∈ P3.layer L p x w (rounds L p x (permanents x.P w)) := ha
  exact script_layer hd hr hg hal.sorted hb ha' hc

theorem recover (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {r' : Replay d x.t} {cs : List (Block d)} {c : Block d}
    {j e : ℕ} {u v : List (SC.Phi.Rec d)} {es : List (List (Ev d))}
    (ha : r ∈ finals L p x (permanents x.P w)) (hbs : bs ∈ group L.block.g r r.work [])
    (hb : b ∈ bs) (ht : b.terminal = .ob j e u) (h : Script L.block.g p.R r b es)
    (ha' : r' ∈ finals L p x (permanents x.P w)) (hcs : cs ∈ group L.block.g r' r'.work [])
    (hc : c ∈ cs) (ht' : c.terminal = .ob j e v) (h' : Script L.block.g p.R r' c es)
    (hspan : b.span = c.span)
    (hsrc : (restrictTo L.block.g p.R r b).src = (restrictTo L.block.g p.R r' c).src) :
    let y := restrictTo L.block.g p.R r b
    let z := restrictTo L.block.g p.R r' c
    y.work = z.work ∧ keys y.steps = keys z.steps ∧
      ReplayScale.spans L p y = ReplayScale.spans L p z := by
  obtain ⟨ys,hy,hw⟩ := h
  obtain ⟨zs,hz,hw'⟩ := h'
  let y := restrictTo L.block.g p.R r b
  let z := restrictTo L.block.g p.R r' c
  have hi : initialWork L.block.g p.R y = initialWork L.block.g p.R z := by
    unfold initialWork y z
    rw [blockers_eq ha ha' hspan,hsrc]
  have hf : y.fixed = z.fixed := fixed_eq hd hr hg ha hbs hb ha' hcs hc hspan hsrc
  let T : Trace d := ⟨fun l => [(l.s,l.e)],z.fixed⟩
  obtain ⟨hk,he,hu,hT⟩ := hw.congr hd hg hw' (congrArg (List.map face) hi) rfl T
  have hu' := kept_eq hd hr hg ha hbs hb ht ha' hcs hc ht' hu
  have hl : b.stretch = c.stretch := by
    rw [← get_stretch hd hr hg ha hbs hb ht hy,he,get_stretch hd hr hg ha' hcs hc ht' hz]
  have heq : y.work = z.work := by
    change b.work = c.work
    rw [Block.work,Block.work,hl,ht,ht',hu']
  refine ⟨heq,hk,?_⟩
  change (Trace.run L.block.g ⟨fun l => [(l.s,l.e)],y.fixed⟩
    (initialWork L.block.g p.R y) y.steps).output y =
    (Trace.run L.block.g T (initialWork L.block.g p.R z) z.steps).output z
  rw [hf]
  change Trace.run L.block.g T (initialWork L.block.g p.R y) y.steps =
    Trace.run L.block.g T (initialWork L.block.g p.R z) z.steps at hT
  change (Trace.run L.block.g T (initialWork L.block.g p.R y) y.steps).output y = _
  rw [hT,Trace.output,Trace.output,heq]


end CritFPTAS.CA1V2J.P16.P16K3.ReqWall
end
