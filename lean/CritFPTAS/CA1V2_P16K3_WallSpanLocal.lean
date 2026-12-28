import CritFPTAS.CA1V2_P16K3_ReqStopWidth
import CritFPTAS.CA1V2_P16K3_WallCover
import CritFPTAS.CA1V2_P7K_S4_b_Walls
import CritFPTAS.CA1V2_P16_alt_agy_W2ReqComp

/-! # Width of one placed interval

Intersect the global cover with one of the final block intervals. At the initial
layer, sites outside the interval can only affect the two end strips. During
the replay, the hull of each move lies inside a single final block. Thus each
continuation used in this interval is charged to a step of its own history.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.Spread
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N SC.Phi.N.lemmaB_inj_aux
open D2 D3 D4 P3 P3.Coordinates P7.Shuffle P16
open private P4.Has P4.Apart P4.region P4.loc P4.at_ob P4.Ob P4.Account P4.accounts
  P4.Account.cover P4.Account.paid P4.compare_spans from CritFPTAS.CA1V2_P4
open private altAgy.restrict_mem altAgy.extract_placement from CritFPTAS.CA1V2_P16_alt_agy_Replay
open private init_cover enlarged enlarged_card advance_cover spans_cover
  from CritFPTAS.CA1V2_P16K3_WallCover
open private altAgy.W2.defaultRho' from CritFPTAS.CA1V2_P16_alt_agy_W2ReqComp

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {d t g m : ℕ} {a : Replay d t} {u : Move d} {C : Finset ℕ}
  {b : Block d} {bs : List (Block d)}

private theorem cut_initial (g t : ℕ) (z : D2.Span) (U V : Finset ℕ)
    (hv : ∀ i, i ∈ V ↔ i ∈ U ∧ i ∈ Icc z.1 z.2) :
    let cells := fun (i : ℕ) => Icc (i-g) (i+2*g)
    (((insert 0 (insert t U)).biUnion cells) ∩ Icc z.1 z.2).card ≤
      (V.card+2) * (3*g+1) + (3*g+2) := by
  let cells := fun (i : ℕ) => Icc (i-g) (i+2*g)
  let A := (insert 0 (insert t V)).biUnion cells
  let B := Icc z.1 (z.1+2*g)
  let D := Icc (z.2-g) z.2
  have sub : ((insert 0 (insert t U)).biUnion cells) ∩ Icc z.1 z.2 ⊆ A ∪ B ∪ D := by
    intro j hj
    obtain ⟨h, hj⟩ := mem_inter.mp hj
    obtain ⟨i,hi,hji⟩ := mem_biUnion.mp h
    by_cases hi' : i ∈ Icc z.1 z.2
    · have hV : i ∈ insert 0 (insert t V) := by
        simp only [mem_insert] at hi
        simp only [mem_insert,hv,hi',and_true]
        exact hi
      exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨i,hV,hji⟩))
    simp only [cells,mem_Icc] at hj hji hi'
    rcases lt_or_ge i z.1 with h|h
    · exact mem_union_left _ (mem_union_right _ (mem_Icc.mpr ⟨hj.1,by omega⟩))
    · exact mem_union_right _ (mem_Icc.mpr ⟨by omega,hj.2⟩)
  have hcard : A.card ≤ (V.card+2) * (3*g+1) := by
    have hh : (insert 0 (insert t V)).card ≤ V.card+2 :=
      (card_insert_le ..).trans (Nat.add_le_add_right (card_insert_le ..) _)
    exact (card_biUnion_le_card_mul _ _ (3*g+1)
      (fun i _ => by rw [Nat.card_Icc]; omega)).trans (Nat.mul_le_mul_right _ hh)
  have hsub := (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))
  dsimp only [B,D] at hsub
  rw [Nat.card_Icc,Nat.card_Icc] at hsub
  exact hsub.trans (by omega)

private theorem extension (hd : 2 ≤ d) (hg : 2 ≤ g) (hi : SC.Phi.Inv g a.work)
    (hu : u ∈ moves g a.work) :
    enlarged g C u ⊆ C ∪ Icc u.hull.1 (u.hull.2+g) := by
  let l : Layer d := ⟨a.work, fun _ _ => 0, []⟩
  have hv : Coordinates.Valid {a.src with centered := ∅} l :=
    ⟨fun _ _ _ _ _ _ => rfl,by simp,by simp [l]⟩
  have hw := (focus_spec (Coordinates.move_focus (l := l) hu).1).1
  change a.work = _ at hw
  have hL := hi.lohi u.left (by rw [hw]; simp)
  have hR := hi.lohi u.right (by rw [hw]; simp)
  have hW : u.word.s ≤ u.word.e := hi.lohi (.wd u.word) (by rw [hw]; simp)
  obtain ⟨_,_,hl,hr⟩ := (Coordinates.result_move hd hg hi hv hu).1
  have hwest : u.hull.1 ≤ west u := by
    simp only [Move.hull,west]
    by_cases hj : jLE u.events = true
    · simp only [hj,Bool.true_and,if_true,hl hj]
      split <;> omega
    · simp [Bool.eq_false_iff.mpr hj]
  have heast : east u ≤ u.hull.2 := by
    simp only [Move.hull,east]
    by_cases hj : jRE u.events = true
    · simp only [hj,Bool.true_and,if_true,hr hj]
      split <;> omega
    · simp [Bool.eq_false_iff.mpr hj]
  have hh := (swept_span (a := a) hd hg hi hu).hit
  intro i hh'
  simp only [enlarged,mem_union,mem_Icc] at hh' ⊢
  rcases hh' with (h|h)|h
  · exact .inl h
  · exact .inr ⟨by omega,by omega⟩
  · exact .inr ⟨by omega,by omega⟩

private theorem cut_skip (hd : 2 ≤ d) (hg : 2 ≤ g) (hi : SC.Phi.Inv g a.work)
    (hu : u ∈ moves g a.work) (hsep : (bs.map Block.span).Pairwise (P4.Apart g))
    (hb : b ∈ bs) (hc : ∀ k ∈ P4.region u.hull, P4.Has (bs.map Block.span) k)
    (hs : ¬swept b u = true) :
    (enlarged g C u ∩ Icc b.span.1 b.span.2).card ≤ (C ∩ Icc b.span.1 b.span.2).card := by
  have hh := swept_span (a := a) hd hg hi hu
  obtain ⟨z,hz,hm⟩ := hc _ (mem_Icc.mpr hh.hit)
  obtain ⟨B,hB,rfl⟩ := List.mem_map.mp hz
  have hx : swept B u = true := decide_eq_true (mem_Icc.mp hm)
  have hy : B.span.1 ≤ u.hull.1 ∧ u.hull.2 ≤ B.span.2 :=
    of_decide_eq_true (hull_inside (by omega) hsep hB hh hc hx)
  refine card_le_card fun i he => ?_
  obtain ⟨hl,hi'⟩ := mem_inter.mp he
  rcases mem_union.mp (extension (a := a) hd hg hi hu hl) with h|h
  · exact mem_inter.mpr ⟨h,hi'⟩
  rw [mem_Icc] at h hi'
  rcases P4.compare_spans hsep (List.mem_map_of_mem hb) (List.mem_map_of_mem hB) with he|he|he
  · exact (hs (by unfold swept; rw [he]; exact hx)).elim
  · omega
  · omega

private theorem cut_take (hd : 2 ≤ d) (hg : 2 ≤ g) (hi : SC.Phi.Inv g a.work)
    (hu : u ∈ moves g a.work) (Z : Finset ℕ) :
    (enlarged g C u ∩ Z).card ≤ (C ∩ Z).card + 4*(g+1) + (u.runs.map Run.len).sum := by
  apply le_trans _ (enlarged_card (a := a) (C := C ∩ Z) hd hg hi hu)
  refine card_le_card fun i he => ?_
  simp only [enlarged,mem_inter,mem_union] at he ⊢
  tauto

private def cutPrice (g R : ℕ) (r : Replay d t) :=
  (2*altCodex2.degree R r.src+2)*(3*g+1) + (3*g+2) + r.steps.length*(4*(g+1)) +
    WallRun.time r

private theorem layer_local (hd : 2 ≤ d) (p : Par) (x : Instc d) (L : Plan d) (w : Word d x.t)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hsep : (bs.map Block.span).Pairwise (P4.Apart L.block.g)) (hb : b ∈ bs)
    {a : Replay d x.t} {n : ℕ} (ha : a ∈ layer L p x w n) (hc : Covers bs a) :
    ∃ C, Encloses L.block.g a C ∧
      (C ∩ Icc b.span.1 b.span.2).card ≤ cutPrice L.block.g p.R (restrictTo L.block.g p.R a b) := by
  induction n generalizing a with
  | zero =>
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
    have hacc : P4.Account p.R (D2.beginReplay L.block.g p.R (permanents x.P w) s) :=
      P4.accounts hd p x L w hr hg (n := 0) (List.mem_map.mpr ⟨s,hs,rfl⟩)
    have hcov : ∀ i ∈ D2.support p.R s, P4.Has (bs.map Block.span) i := by
      intro i hi
      obtain ⟨_,hm,hiy⟩ := P4.Account.cover hacc i hi
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hm
      cases y with
      | wd v => exact hc.free v hy i hiy
      | ob lo hi' att =>
        exact hc.paid i (P4.Account.paid hacc i hi ⟨_,hy,P4.at_ob.mpr ⟨rfl,hiy⟩⟩)
    have hu := support_restrict hs (by omega : 1 ≤ L.block.g) hsep hcov
      (List.mem_map_of_mem hb)
    have hcard := cut_initial L.block.g x.t b.span _ _ hu
    have hd' := altCodex2.support_le hr (altAgy.restrict_mem hs b.span)
    refine ⟨_,(init_cover (g := L.block.g) p x w hs).1,hcard.trans ?_⟩
    have hle := Nat.mul_le_mul_right (3*L.block.g+1) (Nat.add_le_add_right hd' 2)
    unfold cutPrice
    exact (Nat.add_le_add_right hle _).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  | succ n ih =>
    have hn := P7.Stretch.bounds_layer hr hg ha
    rw [layer_succ] at ha
    obtain ⟨a,ha0,h⟩ := List.mem_flatMap.mp ha
    unfold reduce at h
    split at h
    · obtain ⟨⟨u,j⟩,hj,rfl⟩ := List.mem_map.mp h
      have hu : u ∈ moves L.block.g a.work := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hj)
      have hi := (layer_valid p x L w hr hg ha0).1
      obtain ⟨hc',hv⟩ := Covers.preimage hd hg hi (P4.accounts hd p x L w hr hg ha0)
        (P7.Stretch.bounds_layer hr hg ha0) hn hu hc
      obtain ⟨C,hC,hf⟩ := ih ha0 hc'
      refine ⟨_,advance_cover hd hg hi hu hC _ _,?_⟩
      let r := restrictTo L.block.g p.R a b
      let e := u.record L.block.g (insert 0 (insert x.t (permanents x.P w))) j
      have hstep : restrictTo L.block.g p.R (advance L.block.g (permanents x.P w) a u j) b =
          {r with steps := r.steps ++ if swept b u then [e] else []} := by
        change {r with steps := (a.steps ++ [e]).filter (fun e => D4.inside b.span e.origin)} = _
        rw [List.filter_append,List.filter_cons,List.filter_nil]
        rfl
      change _ ≤ cutPrice L.block.g p.R (restrictTo L.block.g p.R
        (advance L.block.g (permanents x.P w) a u j) b)
      rw [hstep]
      change _ ≤ cutPrice L.block.g p.R r at hf
      by_cases hs : swept b u = true
      · have ht := cut_take (a := a) (C := C) hd hg hi hu (Icc b.span.1 b.span.2)
        have he : WallRun.hours e = (u.runs.map Run.len).sum := by
          simp [e,WallRun.hours,Move.record,List.map_map,Function.comp_def,Run.entry]
        simp only [hs,if_true,cutPrice,WallRun.time,List.length_append,List.length_cons,
          List.length_nil,List.map_append,List.sum_append,List.map_cons,List.map_nil,
          List.sum_cons,List.sum_nil,Nat.add_zero,Nat.succ_mul,he] at hf ⊢
        omega
      · rw [if_neg hs,List.append_nil]
        exact (cut_skip (a := a) hd hg hi hu hsep hb hv hs).trans hf
    · rw [List.mem_singleton.mp h] at hc ⊢
      exact ih ha0 hc

open private P4.grouped_slices P4.Slices.free from CritFPTAS.CA1V2_P4
open private ReqStop.marked from CritFPTAS.CA1V2_P16K3_ReqStopWidth

private theorem terminal_local (hC : Encloses g a C)
    (hbs : bs ∈ D4.group g a a.work []) (hb : b ∈ bs)
    (hf : ∀ v, Item.wd v ∈ b.work → Item.wd v ∈ a.work) :
    ∃ m, Icc b.terminal.lo b.terminal.hi ⊆ C ∪ Icc m (m+g) := by
  cases ht : b.terminal with
  | wd v =>
    have hv : Item.wd v ∈ b.work := by simp [Block.work,ht]
    exact ⟨0,((Icc_subset_Icc (le_refl v.s) (Nat.le_add_right v.e g)).trans
      (hC.word _ (hf v hv))).trans subset_union_left⟩
  | ob l r att =>
    obtain ⟨lo,hi,_,stop,_,hz,_⟩ := P7K.S4.wall_terminal _ _ _ hbs _ hb l r att ht
    refine ⟨lo,(Icc_subset_Icc (le_refl l) (Nat.le_add_right r g)).trans ?_⟩
    unfold D4.wallSpans at hz
    refine spans_cover ?_ hz
    intro i hi'
    have hin : i = lo ∨ ∃ y ∈ a.walls, i ∈ Icc y.1 y.2 := by
      split at hi'
      · rcases mem_insert.mp hi' with rfl|hh
        · exact Or.inl rfl
        obtain ⟨y,hy,hiy⟩ := mem_biUnion.mp hh
        exact Or.inr ⟨y,(List.mem_filter.mp (List.mem_toFinset.mp hy)).1,hiy⟩
      · obtain ⟨y,hy,hiy⟩ := mem_biUnion.mp hi'
        exact Or.inr ⟨y,(List.mem_filter.mp (List.mem_toFinset.mp hy)).1,hiy⟩
    rcases hin with rfl|⟨y,hy,hiy⟩
    · exact subset_union_right
    rw [mem_Icc] at hiy
    exact ((Icc_subset_Icc hiy.1 (Nat.add_le_add_right hiy.2 _)).trans (hC.wall _ hy)).trans
      subset_union_left

private def firstPiv (b : Block d) :=
  (b.stretch.map fun v => v.st.cdPiv.getD 0).head?.getD (D4.mark b.terminal)

private theorem block_local (hC : Encloses g a C)
    (hbs : bs ∈ D4.group g a a.work []) (hb : b ∈ bs)
    (hB : P7K.S3w.BlockOK g t b)
    (hf : ∀ v, Item.wd v ∈ b.work → Item.wd v ∈ a.work) :
    b.span.2 + 1 - b.span.1 ≤ (C ∩ Icc b.span.1 b.span.2).card + (g+1) +
      (D4.mark b.terminal - firstPiv b) := by
  obtain ⟨m,hm⟩ := terminal_local hC hbs hb hf
  let Z := Icc b.span.1 b.span.2
  have hsub : Z ⊆ (C ∩ Z) ∪ Icc m (m+g) ∪ Ico (firstPiv b) (D4.mark b.terminal) := by
    intro i hi
    have h := mem_Icc.mp hi
    by_cases hterm : b.terminal.lo ≤ i
    · rcases mem_union.mp (hm (mem_Icc.mpr ⟨hterm,h.2⟩)) with hc|hc
      · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hc,hi⟩))
      · exact mem_union_left _ (mem_union_right _ hc)
    have hmark := (ReqStop.marked hB).1
    cases hs : b.stretch with
    | nil =>
      have hl : b.terminal.lo ≤ i := by simpa [Block.span,hs] using h.1
      contradiction
    | cons v vs =>
      have hl : v.s ≤ i := by simpa [Block.span,hs] using h.1
      have hv : v ∈ b.stretch := by simp [hs]
      have hw : Item.wd v ∈ b.work := by
        rw [Block.work]; exact List.mem_append_left _ (List.mem_map_of_mem hv)
      by_cases hi' : i ≤ v.e
      · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr
          ⟨hC.word _ (hf v hw) (mem_Icc.mpr ⟨hl,by omega⟩),hi⟩))
      obtain ⟨j,hj⟩ := hB.stretchCD v hv
      have hpos := (hB.words v hw).2
      unfold WWord.StPos at hpos
      rw [hj] at hpos
      have hhead : firstPiv b = j := by rw [firstPiv,hs]; simp [hj,WSt.cdPiv]
      rw [hhead]
      exact mem_union_right _ (mem_Ico.mpr ⟨hpos.2.trans (le_of_not_ge hi'),by omega⟩)
  have hcard := (card_le_card hsub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _))
  rw [Nat.card_Ico, show (Icc m (m+g)).card = g+1 by rw [Nat.card_Icc]; omega] at hcard
  simpa only [Z,Nat.card_Icc] using hcard

variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {c : List (Part d x.t)} {I : Part d x.t}

theorem part_degree (hc : c ∈ D8.placements L p x w) (hi : I ∈ c) :
    altAgy.degTotal I.intrinsic = altCodex2.degree p.R I.hist.src := by
  obtain ⟨_,_,_,_,_,_,he,_,hk⟩ := altAgy.extract_placement hc hi
  rw [he,hk]
  rfl


private theorem block_fit (hd : 2 ≤ d) (Q : Quadrature d m) (hr : 1 ≤ p.R)
    (hg : 2 ≤ L.block.g) {a : Replay d x.t}
    (ha : a ∈ finals L p x (permanents x.P w))
    (hbs : bs ∈ D4.group L.block.g a a.work []) (hb : b ∈ bs) :
    b.span.2 + 1 - b.span.1 ≤ cutPrice L.block.g p.R (restrictTo L.block.g p.R a b) +
      (L.block.g+1) + (D4.mark b.terminal - firstPiv b) := by
  let n := rounds L p x (permanents x.P w)
  have ha' : a ∈ P3.layer L p x w n := ha
  obtain ⟨hblock,hsep⟩ := ReqLayout.final_blocks hd hr hg ha hbs
  obtain ⟨l,hl,_⟩ := P3.layer_replay Q L p x w (altAgy.W2.defaultRho' Q x) n ha'
  have halloc := P7.Shuffle.allocate hd hr hg Q (altAgy.W2.defaultRho' Q x) ha hl hbs
  have hcov := halloc.covers_work hd hr hg ha hbs
  obtain ⟨C,hC,hcard⟩ := layer_local hd p x L w hr hg hsep hb ha' hcov
  have hi := (P3.layer_valid p x L w hr hg ha').1
  obtain ⟨hcut,_⟩ := P4.grouped_slices (by omega : 1 ≤ L.block.g) hi
    (P7.Stretch.bounds_layer hr hg ha') (P4.accounts hd p x L w hr hg ha')
    (ws := []) (xs := a.work) (by simp) (by simp) (P3.separated hi.gap hi.lohi) hbs
  have hf : ∀ v, Item.wd v ∈ b.work → Item.wd v ∈ a.work := by
    intro v hv
    exact P4.Slices.free hcut v (List.mem_flatMap.mpr ⟨b,hb,hv⟩)
  exact (block_local hC hbs hb (hblock _ hb) hf).trans
    (Nat.add_le_add_right (Nat.add_le_add_right hcard _) _)

private theorem cut_cost {R : ℕ} {r : Replay d t} (hk : 1 ≤ altCodex2.degree R r.src)
    (hs : r.steps.length ≤ 2*altCodex2.degree R r.src) :
    cutPrice g R r + (g+1) ≤ 100*(g+1)*altCodex2.degree R r.src + WallRun.time r := by
  have hstep := Nat.mul_le_mul_right (4*(g+1)) hs
  have hm := Nat.mul_le_mul_left (g+1) hk
  unfold cutPrice
  nlinarith

/-- One history pays for its entire interval, including a possible stop
at the first wall slice. The coefficient of its continuation time is one. -/
theorem part_width (hd : 2 ≤ d) (Q : Quadrature d m) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hc : c ∈ D8.placements L p x w) (hi : I ∈ c)
    (hk : 1 ≤ altAgy.degTotal I.intrinsic)
    (hs : I.hist.steps.length ≤ 2*altAgy.degTotal I.intrinsic) :
    I.recd.base.last + 1 - I.recd.base.first ≤
      100*(L.block.g+1)*altAgy.degTotal I.intrinsic + WallRun.time I.hist +
        (I.recd.base.tmark - I.recd.base.strPiv.head?.getD I.recd.base.tmark) := by
  classical
  obtain ⟨a,ha,bs,hbs,b,hb,he,_,_⟩ := altAgy.extract_placement hc hi
  have hfit := block_fit hd Q hr hg ha hbs hb
  rw [← he] at hfit
  have hne : c ≠ [] := List.ne_nil_of_mem hi
  have hdec : c ∈ D4.decorate L p x w (c.map Part.hist) :=
    ((of_decide_eq_true (List.mem_filter.mp hc).2).resolve_left hne).1
  obtain ⟨_,hp,hm,hem,_⟩ := ReqLayout.front_spec hdec hi
  have hf : I.recd.base.first = b.span.1 := by
    rw [hem]
    change (skeleton p.R I.hist I.recd.base.tslot).first = _
    rw [he]
    simp only [IRec.first,skeleton,P7K.S3w.restrict_terminal,P7K.S3w.restrict_stretch,Block.span]
    cases b.stretch <;> cases b.terminal <;> rfl
  have hl : I.recd.base.last = b.span.2 := by
    rw [hem]
    change (termRec p.R I.hist.src (terminal I.hist)).e = b.terminal.hi
    rw [he,P7K.S3w.restrict_terminal]
    cases b.terminal <;> rfl
  have hgap : I.recd.base.tmark - I.recd.base.strPiv.head?.getD I.recd.base.tmark =
      D4.mark b.terminal - firstPiv b := by
    rw [hp,hm,he,ReqLayout.pivots,P7K.S3w.restrict_terminal,P7K.S3w.restrict_stretch]
    rfl
  rw [hl,hf,hgap]
  rw [part_degree hc hi] at hk hs ⊢
  exact hfit.trans (Nat.add_le_add_right (cut_cost hk hs) _)


end CritFPTAS.CA1V2J.P16.P16K3.Spread
end
