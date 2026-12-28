import CritFPTAS.CA1V2_P7K_S3w_Sup

/-!
# CA-1 v2, P7K, Step 3 (structure of a residual grouping)

The blocks of a grouping of a residual history (P4 `grouped_slices`: the gap rule of the
D6a reduction, the end sentinels at `0` and `t`, the closed stretches) give every frame its
positional facts `FramePos` (`frame_pos`): the stretch pivots increase inside their words,
the terminal rows sit inside the terminal word, a free terminal ends at least `g` before
`t`, and distinct blocks have disjoint pads (`residual_ctx`).
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P7K.S3w
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words
open private P4.grouped_slices P4.accounts P4.Slices.sep P4.Slices.ord P4.Slices.parent
  P4.Slices.free P4.grouped_gaps P4.piece_gap P4.piece_bounds from CritFPTAS.CA1V2_P4

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {d m : ℕ}

/-- The facts of a block of a residual grouping. -/
structure BlockOK (g t : ℕ) (b : D4.Block d) : Prop where
  stretchCD : ∀ v ∈ b.stretch, ∃ i, v.st = .CD i
  gap : b.work.Pairwise (fun y z => y.hi + g < z.lo)
  ord : ∀ y ∈ b.work, y.lo ≤ y.hi
  words : ∀ v, Item.wd v ∈ b.work → 1 ≤ v.s ∧ v.StPos
  hiT : ∀ y ∈ b.work, y.hi ≤ t
  termT : ∀ v, b.terminal = .wd v → v.e + g < t

theorem residual_blocks (hd : 2 ≤ d) {L : Plan d} {p : Par} {x : Instc d} (hr : 1 ≤ p.R)
    (hg : 2 ≤ L.block.g) {w : Word d x.t} {r : Replay d x.t} (hres : r ∈ P7.residual L p x w)
    {bs : List (D4.Block d)} (hbs : bs ∈ D4.group L.block.g r r.work []) :
    (∀ b ∈ bs, BlockOK L.block.g x.t b) ∧
      (bs.map D4.Block.span).Pairwise (fun a b => a.2 + L.block.g < b.1) := by
  classical
  have hfin : r ∈ finals L p x (permanents x.P w) := (List.mem_filter.mp hres).1
  change r ∈ P3.layer L p x w (rounds L p x (permanents x.P w)) at hfin
  have hv := (P3.layer_valid p x L w hr hg hfin).1
  have hp := P3.separated hv.gap hv.lohi
  have hbound : ∀ y ∈ r.work, y.hi ≤ x.t := by
    obtain ⟨z, hz, _, he⟩ := (P3.Barrier.layer_protected p x L w hr hg hfin).last
    obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.mp hz
    have hzo := hv.lohi z (by rw [hl]; simp)
    intro y hy
    have hp' := hp
    rw [hl] at hy hp'
    rcases List.mem_append.mp hy with hy | hy
    · have := (List.pairwise_append.mp hp').2.2 y hy z List.mem_cons_self
      omega
    · rw [List.mem_singleton.mp hy, he]
  have hterm : ∀ u, Item.wd u ∈ r.work → u.e + L.block.g < x.t := by
    intro u hu
    obtain ⟨a, b, att, hl⟩ := hv.last
    obtain ⟨l, hl'⟩ := List.getLast?_eq_some_iff.mp hl
    have h2 := hbound (.ob a b att) (by rw [hl']; simp)
    have h3 := hv.lohi (.ob a b att) (by rw [hl']; simp)
    have hp' := hp
    rw [hl'] at hu hp'
    rcases List.mem_append.mp hu with hu | hu
    · have h1 := (List.pairwise_append.mp hp').2.2 _ hu _ (List.mem_singleton_self _)
      simp only [Item.hi, Item.lo] at h1 h2 h3
      omega
    · simp at hu
  obtain ⟨hs, hcl⟩ := P4.grouped_slices (by omega : 1 ≤ L.block.g) hv hbound
    (P4.accounts hd p x L w hr hg hfin) (ws := []) (xs := r.work) (by simp) (by simp) hp hbs
  have hsep := P4.Slices.sep hs
  refine ⟨fun b hb => ?_, P4.grouped_gaps hsep⟩
  have hwork : ∀ y ∈ b.work, y ∈ bs.flatMap D4.Block.work :=
    fun y hy => List.mem_flatMap.mpr ⟨b, hb, hy⟩
  refine ⟨(hcl b hb).1, P4.piece_gap hsep hb, fun y hy => P4.Slices.ord hs y (hwork y hy), ?_, ?_, ?_⟩
  · intro v hv'
    have h := P4.Slices.free hs v (hwork _ hv')
    simp only [List.map_nil, List.nil_append] at h
    exact hv.pos v (mem_words h)
  · intro y hy
    obtain ⟨z, hz, _, hz2⟩ := P4.Slices.parent hs y (hwork y hy)
    simp only [List.map_nil, List.nil_append] at hz
    exact hz2.trans (hbound z hz)
  · intro v hv'
    have hm : Item.wd v ∈ b.work := by
      rw [D4.Block.work, ← hv']
      simp
    have h := P4.Slices.free hs v (hwork _ hm)
    simp only [List.map_nil, List.nil_append] at h
    exact hterm v h

theorem restrict_terminal {t : ℕ} (g R : ℕ) (a : Replay d t) (b : D4.Block d) :
    D4.terminal (D4.restrictTo g R a b) = b.terminal := by
  change (b.stretch.map Item.wd ++ [b.terminal]).getLast?.getD _ = _
  simp

theorem restrict_stretch {t : ℕ} (g R : ℕ) (a : Replay d t) (b : D4.Block d) :
    D4.stretch (D4.restrictTo g R a b) = b.stretch := by
  change SC.Phi.words (b.stretch.map Item.wd ++ [b.terminal]).dropLast = _
  rw [List.dropLast_concat]
  unfold SC.Phi.words
  simp [List.filterMap_map]

theorem zip_maps {α β γ : Type} (l : List α) (f : α → β) (g : α → γ) :
    (l.map f).zip (l.map g) = l.map (fun a => (f a, g a)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem find_sorted {l : List (SC.Phi.Rec d × ℕ)} (hp : l.Pairwise (fun a b => a.1.e < b.1.s))
    {v : SC.Phi.Rec d} {i : ℕ} (hm : (v, i) ∈ l) (hv : v.s ≤ i ∧ i ≤ v.e) :
    l.find? (fun q => decide (q.1.s ≤ i ∧ i ≤ q.1.e)) = some (v, i) := by
  induction l with
  | nil => simp at hm
  | cons a l ih =>
    rw [List.find?_cons]
    obtain ⟨ha, hp'⟩ := List.pairwise_cons.mp hp
    rcases List.mem_cons.mp hm with he | hm'
    · subst he
      simp [hv]
    · have h1 := ha _ hm'
      have hf : ¬ (a.1.s ≤ i ∧ i ≤ a.1.e) := by
        rintro ⟨_, h2⟩
        simp only at h1
        omega
      simp only [hf, decide_false]
      exact ih hp' hm'

theorem find_none {l : List (SC.Phi.Rec d × ℕ)} {i : ℕ} (h : ∀ q ∈ l, q.1.e < i) :
    l.find? (fun q => decide (q.1.s ≤ i ∧ i ≤ q.1.e)) = none := by
  rw [List.find?_eq_none]
  intro q hq hc
  have := h q hq
  simp only [decide_eq_true_eq] at hc
  omega

/-- **Positions of a frame of a residual block.** -/
theorem frame_pos {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t} {r : Replay d x.t}
    {b : D4.Block d} (hb : BlockOK L.block.g x.t b) {F : D4.Frame d x.t}
    (hF : F ∈ D4.frames L p x w (D4.restrictTo L.block.g p.R r b)) : FramePos L x F := by
  obtain ⟨hh, s, _, front, hfront, back, hback, he⟩ := frame_shape hF
  have hterm := restrict_terminal L.block.g p.R r b
  have hstr := restrict_stretch L.block.g p.R r b
  have hB := back_facts hback
  have hfr := front_facts hfront
  have hrows : D4.rows F.recd = front ++ back := by rw [he, rows_project]
  have hfirst : F.recd.base.first = b.span.1 := by
    rw [he]
    change (D4.skeleton p.R (D4.restrictTo L.block.g p.R r b) s).first = _
    simp only [IRec.first, D4.skeleton, hstr, hterm, D4.Block.span]
    cases b.stretch <;> cases b.terminal <;> rfl
  have hlast : F.recd.base.last = b.terminal.hi := by
    rw [he]
    change (D4.termRec p.R (D4.restrictTo L.block.g p.R r b).src
      (D4.terminal (D4.restrictTo L.block.g p.R r b))).e = _
    rw [hterm]
    cases b.terminal <;> rfl
  have htk : F.recd.base.tkind = D4.kind b.terminal := by
    rw [he]
    change D4.kind (D4.terminal _) = _
    rw [hterm]
  have htm : F.recd.base.tmark = D4.mark b.terminal := by
    rw [he]
    change D4.mark (D4.terminal _) = _
    rw [hterm]
  have hsp : F.recd.base.strPiv = b.stretch.map (fun v => v.st.cdPiv.getD 0) := by
    rw [he]
    change (D4.stretch _).map _ = _
    rw [hstr]
  have hsr : F.recd.base.str = b.stretch.map WWord.toRec := by
    rw [he]
    change (D4.stretch _).map _ = _
    rw [hstr]
  -- block positions
  have hwork : b.work = b.stretch.map Item.wd ++ [b.terminal] := rfl
  have hgap := hb.gap
  rw [hwork, List.pairwise_append] at hgap
  have hsw : b.stretch.Pairwise (fun v v' => v.e + L.block.g < v'.s) :=
    List.pairwise_map.mp hgap.1
  have hst : ∀ v ∈ b.stretch, v.e + L.block.g < b.terminal.lo := fun v hv =>
    hgap.2.2 (.wd v) (List.mem_map.mpr ⟨v, hv, rfl⟩) b.terminal (List.mem_singleton_self _)
  have hmemw : ∀ v ∈ b.stretch, Item.wd v ∈ b.work := fun v hv => by
    rw [hwork]
    exact List.mem_append_left _ (List.mem_map.mpr ⟨v, hv, rfl⟩)
  have htw : b.terminal ∈ b.work := by
    rw [hwork]
    simp
  have hbnd : ∀ y ∈ b.work, b.span.1 ≤ y.lo ∧ y.hi ≤ b.span.2 :=
    fun y hy => P4.piece_bounds hb.gap hb.ord hy
  have hsv : ∀ v ∈ b.stretch, ∃ i, v.st = .CD i ∧ v.s ≤ i ∧ i ≤ v.e ∧ b.span.1 ≤ v.s ∧
      v.e < b.terminal.lo := by
    intro v hv
    obtain ⟨i, hi⟩ := hb.stretchCD v hv
    have hp := (hb.words v (hmemw v hv)).2
    unfold WWord.StPos at hp
    rw [hi] at hp
    exact ⟨i, hi, hp.1, hp.2, (hbnd _ (hmemw v hv)).1, by have := hst v hv; omega⟩
  have htlo : b.span.1 ≤ b.terminal.lo := (hbnd _ htw).1
  have htord : b.terminal.lo ≤ b.terminal.hi := hb.ord _ htw
  have hspan2 : b.span.2 = b.terminal.hi := rfl
  -- the pivots of the stretch
  have hpiv : ∀ i ∈ F.recd.base.strPiv, ∃ v ∈ b.stretch, v.st = .CD i ∧ v.s ≤ i ∧ i ≤ v.e ∧
      b.span.1 ≤ v.s ∧ v.e < b.terminal.lo := by
    intro i hi
    rw [hsp] at hi
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hi
    obtain ⟨j, hj, h1, h2, h3, h4⟩ := hsv v hv
    refine ⟨v, hv, ?_, ?_, ?_, h3, h4⟩ <;> simp only [hj, WSt.cdPiv, Option.getD_some] <;> omega
  -- the rows
  have hfront_row : ∀ q ∈ front, ∃ i ∈ F.recd.base.strPiv, q.2.wd = i ∧ q.2.nm = none ∧ q.1.pos = i := by
    intro q hq
    obtain ⟨i, hi, h⟩ := forall₂_mem hfr hq
    rw [he]
    exact ⟨i, hi, h.1, h.2.1, h.2.2.1⟩
  have hback_pos : ∀ q ∈ back, ∃ u, b.terminal = .wd u ∧ u.s ≤ q.1.pos ∧ q.1.pos ≤ u.e := by
    intro q hq
    cases ht : b.terminal with
    | ob lo hi att =>
      exfalso
      have hk : D4.kind (D4.terminal (D4.restrictTo L.block.g p.R r b)) = .wall := by
        rw [hterm, ht]
        rfl
      rw [hB.wall hk] at hq
      simp at hq
    | wd u =>
      have hp := (hb.words u (by rw [← ht]; exact htw)).2
      exact ⟨u, rfl, hB.pos u (by rw [hterm, ht]) hp q hq⟩
  have hback_wd : ∀ q ∈ back, q.2.wd = F.recd.base.tmark := by
    intro q hq
    rw [htm, ← hterm]
    exact (hB.row q hq).2.1
  have hu_lo : ∀ u, b.terminal = .wd u → b.span.1 ≤ u.s ∧ u.e = b.terminal.hi := by
    intro u hu
    rw [hu] at htlo ⊢
    exact ⟨htlo, rfl⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `ℓ₀ ≤ first` off walls
    intro hw
    rw [hfirst]
    rw [htk] at hw
    cases hbs : b.stretch with
    | nil =>
      cases ht : b.terminal with
      | ob lo hi att =>
        rw [ht] at hw
        exact absurd rfl hw
      | wd u =>
        have h1 := (hb.words u (by rw [← ht]; exact htw)).1
        unfold D4.Block.span
        rw [hbs, ht]
        exact h1
    | cons v vs =>
      have h1 := (hb.words v (hmemw v (by rw [hbs]; simp))).1
      unfold D4.Block.span
      rw [hbs]
      exact h1
  · rw [hfirst, hlast]
    omega
  · rw [hlast]
    exact hb.hiT _ htw
  · intro hw
    rw [htk] at hw
    rw [hlast]
    cases ht : b.terminal with
    | ob lo hi att =>
      rw [ht] at hw
      exact absurd rfl hw
    | wd u =>
      have := hb.termT u ht
      change u.e + L.block.g ≤ x.t + 1
      omega
  · rw [hfirst, hlast, htm]
    cases ht : b.terminal with
    | ob lo hi att =>
      rw [ht] at htlo htord
      exact ⟨htlo, htord⟩
    | wd u =>
      have hp := (hb.words u (by rw [← ht]; exact htw)).2
      rw [ht] at htlo htord
      change b.span.1 ≤ u.st.cdPiv.getD u.s ∧ u.st.cdPiv.getD u.s ≤ u.e
      change b.span.1 ≤ u.s at htlo
      change u.s ≤ u.e at htord
      unfold WWord.StPos at hp
      cases hs' : u.st <;> rw [hs'] at hp <;> simp only [WSt.cdPiv, Option.getD_some,
        Option.getD_none] <;> omega
  · intro q hq
    rw [hrows] at hq
    rw [hfirst, hlast]
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨i, hi, _, _, hpos⟩ := hfront_row q hq
      obtain ⟨v, _, _, h1, h2, h3, h4⟩ := hpiv i hi
      rw [hpos]
      omega
    · obtain ⟨u, hu, h1, h2⟩ := hback_pos q hq
      obtain ⟨h3, h4⟩ := hu_lo u hu
      omega
  · intro q hq
    rw [hrows] at hq
    rw [hfirst, hlast]
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨i, hi, hwd, _, _⟩ := hfront_row q hq
      obtain ⟨v, _, _, h1, h2, h3, h4⟩ := hpiv i hi
      rw [hwd]
      omega
    · rw [hback_wd q hq, htm]
      cases ht : b.terminal with
      | ob lo hi att =>
        rw [ht] at htlo htord
        exact ⟨htlo, htord⟩
      | wd u =>
        have hp := (hb.words u (by rw [← ht]; exact htw)).2
        rw [ht] at htlo htord
        change b.span.1 ≤ u.st.cdPiv.getD u.s ∧ u.st.cdPiv.getD u.s ≤ u.e
        change b.span.1 ≤ u.s at htlo
        change u.s ≤ u.e at htord
        unfold WWord.StPos at hp
        cases hs' : u.st <;> rw [hs'] at hp <;> simp only [WSt.cdPiv, Option.getD_some,
          Option.getD_none] <;> omega
  · -- the row word
    have hzip : F.recd.base.str.zip F.recd.base.strPiv =
        b.stretch.map (fun v => (v.toRec, v.st.cdPiv.getD 0)) := by
      rw [hsr, hsp, zip_maps]
    have hzp : (b.stretch.map (fun v => (v.toRec, v.st.cdPiv.getD 0))).Pairwise
        (fun a b => a.1.e < b.1.s) := by
      rw [List.pairwise_map]
      exact hsw.imp (fun {a b} h => by show a.e < b.s; omega)
    intro q hq
    rw [hrows] at hq
    unfold IRec.rowWord
    rw [hzip]
    rcases List.mem_append.mp hq with hq | hq
    · obtain ⟨i, hi, hwd, _, hpos⟩ := hfront_row q hq
      obtain ⟨v, hv, hcd, h1, h2, _, _⟩ := hpiv i hi
      have hmem : (v.toRec, i) ∈ b.stretch.map (fun v => (v.toRec, v.st.cdPiv.getD 0)) :=
        List.mem_map.mpr ⟨v, hv, by simp [hcd, WSt.cdPiv]⟩
      rw [hpos, find_sorted hzp hmem ⟨h1, h2⟩, hwd]
    · obtain ⟨u, hu, h1, h2⟩ := hback_pos q hq
      have hnone : ∀ z ∈ b.stretch.map (fun v => (v.toRec, v.st.cdPiv.getD 0)), z.1.e < q.1.pos := by
        intro z hz
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hz
        have := hst v hv
        rw [hu] at this
        change v.e < q.1.pos
        change v.e + L.block.g < u.s at this
        omega
      rw [find_none hnone]
      exact hback_wd q hq
  · -- distinct (position, role) keys
    rw [hrows, List.map_append]
    have hfk : front.map (fun q => (q.1.pos, roleField q)) =
        F.recd.base.strPiv.map (fun i => (i, 0)) := by
      have := forall₂_map_eq (u := fun i => (i, 0)) (v := fun q : D4.Inc d => (q.1.pos, roleField q))
        (fun i q h => by simp [roleField, h.2.1, h.2.2.1]) hfr
      rw [he]
      exact this
    have hpn : F.recd.base.strPiv.Nodup := by
      rw [hsp]
      have hsorted : (b.stretch.map (fun v => v.st.cdPiv.getD 0)).Pairwise (· < ·) := by
        rw [List.pairwise_map]
        refine List.Pairwise.imp_of_mem ?_ hsw
        intro v v' hv hv' hvv
        obtain ⟨i, hi, h1, h2, _⟩ := hsv v hv
        obtain ⟨i', hi', h1', h2', _⟩ := hsv v' hv'
        simp only [hi, hi', WSt.cdPiv, Option.getD_some]
        omega
      exact hsorted.nodup
    refine List.nodup_append.mpr ⟨?_, hB.key, ?_⟩
    · rw [hfk]
      exact hpn.map fun a b h => by simpa using h
    · intro a ha b' hb' hab
      rw [hfk] at ha
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb'
      obtain ⟨v, _, _, _, h2, _, h4⟩ := hpiv i hi
      obtain ⟨u, hu, h5, _⟩ := hback_pos q hq
      have := congrArg Prod.fst hab
      simp only at this
      rw [hu] at h4
      change v.e < u.s at h4
      omega

theorem frame_span {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t} {r : Replay d x.t}
    {b : D4.Block d} {F : D4.Frame d x.t}
    (hF : F ∈ D4.frames L p x w (D4.restrictTo L.block.g p.R r b)) :
    F.recd.base.first = b.span.1 ∧ F.recd.base.last = b.span.2 := by
  obtain ⟨_, s, _, front, _, back, _, he⟩ := frame_shape hF
  have hterm := restrict_terminal L.block.g p.R r b
  have hstr := restrict_stretch L.block.g p.R r b
  constructor
  · rw [he]
    change (D4.skeleton p.R (D4.restrictTo L.block.g p.R r b) s).first = _
    simp only [IRec.first, D4.skeleton, hstr, hterm, D4.Block.span]
    cases b.stretch <;> cases b.terminal <;> rfl
  · rw [he]
    change (D4.termRec p.R (D4.restrictTo L.block.g p.R r b).src
      (D4.terminal (D4.restrictTo L.block.g p.R r b))).e = b.terminal.hi
    rw [hterm]
    cases b.terminal <;> rfl

theorem padIv_disj {g f₁ l₁ f₂ l₂ : ℕ} (hg : 1 ≤ g) (h : l₁ + g < f₂) :
    Disjoint (padIv g f₁ l₁) (padIv g f₂ l₂) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  have ha' := (Finset.mem_Icc.mp ha).2
  have hb' := (Finset.mem_Icc.mp hb).1
  have h0 : ell0 = 1 := rfl
  rw [h0] at ha' hb'
  omega

/-- **The frames of a residual grouping form a context** (`Ctx`). -/
theorem residual_ctx (hd : 2 ≤ d) {L : Plan d} {p : Par} {x : Instc d} (hr : 1 ≤ p.R)
    (hg : 2 ≤ L.block.g) {w : Word d x.t} {r : Replay d x.t} (hres : r ∈ P7.residual L p x w)
    {bs : List (D4.Block d)} (hbs : bs ∈ D4.group L.block.g r r.work [])
    {fs : List (D4.Frame d x.t)}
    (hfs : fs ∈ D4.product ((bs.map (D4.restrictTo L.block.g p.R r)).map (D4.frames L p x w))) :
    Ctx L x fs := by
  obtain ⟨hblk, hsep⟩ := residual_blocks hd hr hg hres hbs
  rw [List.map_map] at hfs
  have hF2 := product_map_iff.mp hfs
  refine ⟨by omega, ?_, ?_, ?_⟩
  · intro F hF
    obtain ⟨b, _, hFb⟩ := forall₂_mem hF2 hF
    exact frame_gen hFb
  · intro F hF
    obtain ⟨b, hb, hFb⟩ := forall₂_mem hF2 hF
    exact frame_pos (hblk b hb) hFb
  · intro i j hij
    have hlen := hF2.length_eq
    have hi : i.val < bs.length := by omega
    have hj : j.val < bs.length := by omega
    have hFi := hF2.get hi i.isLt
    have hFj := hF2.get hj j.isLt
    obtain ⟨hf1, hl1⟩ := frame_span hFi
    obtain ⟨hf2, hl2⟩ := frame_span hFj
    have hg' : L.block.toV1.g = L.block.g := rfl
    unfold IRec.pad
    change Disjoint (padIv L.block.toV1.g (fs.get ⟨i.val, i.isLt⟩).recd.base.first
      (fs.get ⟨i.val, i.isLt⟩).recd.base.last) (padIv L.block.toV1.g
      (fs.get ⟨j.val, j.isLt⟩).recd.base.first (fs.get ⟨j.val, j.isLt⟩).recd.base.last)
    rw [hf1, hl1, hf2, hl2, hg']
    have hne : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have h1 := hsep.rel_get_of_lt (a := ⟨i.val, by simpa using hi⟩)
        (b := ⟨j.val, by simpa using hj⟩) hlt
      simp only [List.get_eq_getElem, List.getElem_map] at h1
      exact padIv_disj (by omega) h1
    · have h1 := hsep.rel_get_of_lt (a := ⟨j.val, by simpa using hj⟩)
        (b := ⟨i.val, by simpa using hi⟩) hlt
      simp only [List.get_eq_getElem, List.getElem_map] at h1
      exact (padIv_disj (by omega) h1).symm

end CritFPTAS.CA1V2J.P7K.S3w
