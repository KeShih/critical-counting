import CritFPTAS.CA1V2_P16K3_WallSpan

/-! A site of the original support survives in each actual block.
Free words and paid walls retain such a site through every move.
The extra left stop in a wall grouping belongs to the first block,
which also contains the receiving stretch. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.WallDegreeLocal
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N SC.Phi.N.lemmaB_inj_aux
open D2 D3 D4 P3 P16
open scoped Classical
open private P4.Has P4.region P4.loc P4.has_loc P4.accounts P4.Account.cover
  P4.grouped_slices P4.Slices.sep P4.Slices.ord P4.Slices.cover P4.Slices.free
  P4.grouped_gaps P4.piece_gap P4.piece_bounds
  P4.front P4.back P4.eaten P4.window P4.new_list from CritFPTAS.CA1V2_P4
open private P5.wall_bounds from CritFPTAS.CA1V2_P5
open private InitialWall.bounds InitialWall.Bounds.paid_bound InitialWall.Bounds.hull
  InitialWall.point_close from CritFPTAS.CA1V2_P16K3_WallSpan
open private altAgy.extract_placement altAgy.restrict_mem from CritFPTAS.CA1V2_P16_alt_agy_Replay

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {d t g : ℕ} {U : Finset ℕ} {z : D2.Span}

private def Hits (U : Finset ℕ) (z : D2.Span) : Prop :=
  ∃ i ∈ U, i ∈ Icc z.1 z.2

private theorem larger {y : D2.Span} (h : Hits U y) (hl : z.1 ≤ y.1) (hr : y.2 ≤ z.2) :
    Hits U z := by
  obtain ⟨i,hi,hiy⟩ := h
  exact ⟨i,hi,Icc_subset_Icc hl hr hiy⟩

private theorem from_piece {S : Finset ℕ} {y : D2.Span}
    (hs : ∀ i ∈ S, i ≤ t) (hz : z ∈ spans g t S)
    (hy : z.1 ∈ Icc y.1 y.2) (hsub : Icc y.1 y.2 ⊆ S) (hh : Hits U y) :
    Hits U z := by
  have he := P3.mem_spans.mp hz
  have hc : Icc y.1 y.2 ⊆ closeSet g t S :=
    fun i hi => InitialWall.point_close _ (hsub hi) (hs i (hsub hi))
  obtain ⟨hl,hr⟩ := he.contains (mem_Icc.mpr ⟨le_rfl,he.ord⟩) hy hc
  exact larger hh hl hr

private theorem merged {xs : List D2.Span}
    (h : ∀ y ∈ xs, y.2 ≤ t ∧ Hits U y)
    (hz : z ∈ spans g t (xs.toFinset.biUnion fun y => Icc y.1 y.2)) :
    z.2 ≤ t ∧ Hits U z := by
  have he := P3.mem_spans.mp hz
  have ht : ∀ i ∈ xs.toFinset.biUnion (fun y => Icc y.1 y.2), i ≤ t := by
    intro i hi
    obtain ⟨y,hy,hiy⟩ := mem_biUnion.mp hi
    exact (mem_Icc.mp hiy).2.trans (h _ (List.mem_toFinset.mp hy)).1
  obtain ⟨y,hy,hiy⟩ := mem_biUnion.mp (he.ends ht).1
  exact ⟨he.le, from_piece (y := y) ht hz hiy (fun _ hj => mem_biUnion.mpr ⟨y,hy,hj⟩)
    (h _ (List.mem_toFinset.mp hy)).2⟩

private def Active (R : ℕ) (a : Replay d t) : Prop :=
  (∀ v, Item.wd v ∈ a.work → Hits (D2.support R a.src) (v.s,v.e)) ∧
  (∀ y ∈ a.walls, y.2 ≤ t ∧ Hits (D2.support R a.src) y)

private theorem initial (p : Par) (x : Instc d) (w : Word d x.t)
    {s : Source d x.t} (hs : s ∈ original x) :
    Active p.R (beginReplay g p.R (permanents x.P w) s) := by
  let P := insert 0 (insert x.t (permanents x.P w))
  let V := D2.support p.R s
  have h := InitialWall.bounds p x w s hs
  constructor
  · intro v hv
    change Item.wd v ∈ (spans g x.t (V ∪ P)).map (item p.R s P) at hv
    obtain ⟨y,hy,he⟩ := List.mem_map.mp hv
    unfold item at he
    split at he
    · rename_i hdis
      cases Item.wd.inj he
      have ht : ∀ i ∈ V ∪ P, i ≤ x.t :=
        fun i hi => (mem_union.mp hi).elim (h.ub i) (h.pb i)
      have hI := P3.mem_spans.mp hy
      have hm : y.1 ∈ Icc y.1 y.2 := mem_Icc.mpr ⟨le_rfl,hI.ord⟩
      exact ⟨y.1,(mem_union.mp (hI.ends ht).1).resolve_right
        (fun hp => disjoint_left.mp hdis hp hm),hm⟩
    · contradiction
  · intro z hz
    change z ∈ spans g x.t (InitialWall.paidSites g x.t P V) at hz
    have hI := P3.mem_spans.mp hz
    obtain ⟨y,hy,hiy⟩ := mem_biUnion.mp (hI.ends (InitialWall.Bounds.paid_bound h)).1
    have hm : ¬ Disjoint V (Icc y.1 y.2) := by
      intro he
      simp [InitialWall.attach,he] at hiy
    obtain ⟨o,_,he,hsub,_⟩ := InitialWall.Bounds.hull h (List.mem_toFinset.mp hy) hm
    have hc : InitialWall.attach g P V y ⊆ InitialWall.paidSites g x.t P V :=
      fun _ hj => mem_biUnion.mpr ⟨y,hy,hj⟩
    obtain ⟨i,hi,hyi⟩ := not_disjoint_iff.mp hm
    have hmem := hsub hyi
    rw [he] at hiy hc hmem
    exact ⟨hI.le,from_piece (y := (min y.1 o,max y.2 o)) (InitialWall.Bounds.paid_bound h) hz hiy hc
      ⟨i,hi,hmem⟩⟩

variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t} {a : Replay d x.t}

private theorem active (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) {n : ℕ}
    (ha : a ∈ P3.layer L p x w n) : Active p.R a := by
  induction n generalizing a with
  | zero =>
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
    exact initial p x w hs
  | succ n ih =>
    have ht := P7.Stretch.bounds_layer hr hg ha
    rw [P3.layer_succ] at ha
    obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp ha
    unfold reduce at h
    split at h
    · obtain ⟨⟨u,j⟩,hj,rfl⟩ := List.mem_map.mp h
      have hu : u ∈ moves L.block.g b.work :=
        List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hj)
      have hi := (P3.layer_valid p x L w hr hg hb).1
      have hsw := P7.Shuffle.swept_span (a := b) hd hg hi hu
      have hof := (focus_spec
        (P3.Coordinates.move_focus (l := ⟨b.work,fun _ _ => 0,[]⟩) hu).1).1
      change b.work = _ at hof
      have hbb := ih hb
      have hf := hbb.1 u.word (by rw [hof]; simp)
      have hpart := hsw.within u.word (by simp [P4.eaten])
      have hh : Hits (D2.support p.R b.src) u.hull := larger hf hpart.1 hpart.2
      constructor
      · intro v hv
        change Item.wd v ∈ u.work at hv
        rw [P4.new_list,List.mem_append,List.mem_cons] at hv
        by_cases he : u.result = .wd v
        · have hbnd := hsw.sub
          rw [he] at hbnd
          exact larger hh hbnd.1 hbnd.2
        · apply hbb.1
          rw [P4.window (r := u) hof]
          simp only [List.mem_append]
          tauto
      · intro z hz
        change z ∈ u.walls L.block.g x.t b.walls at hz
        unfold Move.walls at hz
        split at hz
        · refine merged (xs := u.hull :: b.walls) ?_ hz
          intro y hy
          rcases List.mem_cons.mp hy with rfl | hy
          · have hm : u.result ∈ u.work := by simp [Move.work,wrap]
            exact ⟨hsw.sub.2.trans (ht u.result hm),hh⟩
          · exact hbb.2 _ hy
        · exact hbb.2 _ hz
    · rw [List.mem_singleton.mp h]
      exact ih hb

private theorem slice_hits {r : Replay d t} {R lo hi : ℕ} {stop : Bool}
    (ha : Active R r) (hz : z ∈ D4.wallSpans g r lo hi stop)
    (hne : stop = true → lo < z.1) : Hits (D2.support R r.src) z := by
  let Y := (r.walls.filter (D4.enclosed (lo,hi))).toFinset.biUnion fun y => Icc y.1 y.2
  let S := if stop then insert lo Y else Y
  have hI := P3.mem_spans.mp hz
  have ht : ∀ i ∈ S, i ≤ t := by
    have hv : ∀ i ∈ Y, i ≤ t := by
      intro i hi'
      obtain ⟨y,hy,hiy⟩ := mem_biUnion.mp hi'
      exact (mem_Icc.mp hiy).2.trans
        (ha.2 y (List.mem_filter.mp (List.mem_toFinset.mp hy)).1).1
    intro i hi'
    unfold S at hi'
    split at hi'
    · rcases mem_insert.mp hi' with rfl | hi'
      · exact (P5.wall_bounds hz).1.trans (hI.ord.trans hI.le)
      · exact hv i hi'
    · exact hv i hi'
  have hy : z.1 ∈ Y := by
    have he : z.1 ∈ S := (hI.ends ht).1
    unfold S at he
    split at he
    · rename_i he'
      exact (mem_insert.mp he).resolve_left (hne he').ne'
    · exact he
  obtain ⟨y,hy,hiy⟩ := mem_biUnion.mp hy
  refine from_piece (y := y) ht hz hiy ?_ (ha.2 y
    (List.mem_filter.mp (List.mem_toFinset.mp hy)).1).2
  intro j hj
  have hj' : j ∈ Y := mem_biUnion.mpr ⟨y,hy,hj⟩
  unfold S
  split
  · exact mem_insert_of_mem hj'
  · exact hj'

private theorem grouped {r : Replay d t} {R : ℕ} (ha : Active R r)
    {xs : List (Item d)} {ws : List (WWord d)} {bs : List (Block d)}
    (hbs : bs ∈ D4.group g r xs ws) :
    ∀ B ∈ bs, (∃ v, Item.wd v ∈ B.work) ∨ Hits (D2.support R r.src) B.span := by
  induction xs generalizing ws bs with
  | nil =>
    rw [D4.group] at hbs
    split at hbs <;> simp at hbs
    subst bs
    simp
  | cons y ys ih =>
    cases y with
    | wd v =>
      rw [D4.group] at hbs
      split at hbs
      · contradiction
      have close (h : bs ∈ (D4.group g r ys []).map (⟨ws,.wd v⟩ :: ·)) :
          ∀ B ∈ bs, (∃ u, Item.wd u ∈ B.work) ∨ Hits (D2.support R r.src) B.span := by
        obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h
        intro B hB
        rcases List.mem_cons.mp hB with rfl | hB
        · exact .inl ⟨v,by simp [Block.work]⟩
        · exact ih hl B hB
      split at hbs
      · exact (List.mem_append.mp hbs).elim close fun h => ih h
      · exact close hbs
    | ob lo hi att =>
      rw [D4.group] at hbs
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hbs
      intro B hB
      rcases List.mem_append.mp hB with hB | hB
      · unfold D4.wallBlocks at hB
        split at hB
        · contradiction
        · rename_i z zs hz
          have hzm : z ∈ D4.wallSpans g r lo hi (!ws.isEmpty) := by simp [hz]
          rcases List.mem_cons.mp hB with rfl | hB
          · cases ws with
            | nil => exact .inr (slice_hits ha hzm (by simp))
            | cons v vs => exact .inl ⟨v,by simp [Block.work]⟩
          · obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hB
            have hs : (D4.wallSpans g r lo hi (!ws.isEmpty)).Pairwise (fun a b => a.1 < b.1) := by
              unfold D4.wallSpans D2.spans
              rw [List.pairwise_map]
              exact (D2.runStarts _).sortedLT_sort.pairwise
            rw [hz] at hs
            have hum : u ∈ D4.wallSpans g r lo hi (!ws.isEmpty) := by simp [hz,hu]
            exact .inr (slice_hits ha hum fun _ =>
              (P5.wall_bounds hzm).1.trans_lt ((List.pairwise_cons.mp hs).1 u hu))
      · exact ih hl B hB

/-- Every block, including a wall with no preceding words, retains a source site. -/
theorem block_site (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (ha : a ∈ finals L p x (permanents x.P w))
    {bs : List (Block d)} (hbs : bs ∈ D4.group L.block.g a a.work [])
    {B : Block d} (hB : B ∈ bs) :
    (D2.support p.R (D4.restrictSource a.src B.span)).Nonempty := by
  change a ∈ P3.layer L p x w (rounds L p x (permanents x.P w)) at ha
  have hsrc := (P3.layer_reach p x L w ha).1
  have hinv := (P3.layer_valid p x L w hr hg ha).1
  have hacc := P4.accounts hd p x L w hr hg ha
  have hs := (P4.grouped_slices (by omega : 1 ≤ L.block.g) hinv
    (P7.Stretch.bounds_layer hr hg ha) hacc (ws := []) (xs := a.work)
    (by simp) (by simp) (P3.separated hinv.gap hinv.lohi) hbs).1
  have bounds (b : Block d) (hb : b ∈ bs) {y} (hy : y ∈ b.work) :=
    P4.piece_bounds (P4.piece_gap (P4.Slices.sep hs) hb)
      (fun v hv => P4.Slices.ord hs v (List.mem_flatMap.mpr ⟨b,hb,hv⟩)) hy
  have cov : ∀ i ∈ D2.support p.R a.src, P4.Has (bs.map Block.span) i := by
    intro i hi
    obtain ⟨y,hy,hy'⟩ := P4.has_loc.mp (P4.Slices.cover hs _ hi (P4.Account.cover hacc _ hi))
    obtain ⟨C,hC,hcy⟩ := List.mem_flatMap.mp hy
    obtain ⟨hl,hu⟩ := bounds C hC hcy
    exact ⟨C.span,List.mem_map_of_mem hC,Icc_subset_Icc hl hu hy'⟩
  have hact := active hd hr hg ha
  have hit : Hits (D2.support p.R a.src) B.span := by
    rcases grouped hact hbs B hB with ⟨v,hv⟩ | h
    · have hm : Item.wd v ∈ a.work :=
        P4.Slices.free hs v (List.mem_flatMap.mpr ⟨B,hB,hv⟩)
      obtain ⟨hl,hu⟩ := bounds B hB hv
      exact larger (hact.1 _ hm) hl hu
    · exact h
  obtain ⟨i,hi,hbi⟩ := hit
  exact ⟨i,(P7.Shuffle.support_restrict hsrc (by omega : 1 ≤ L.block.g)
    (P4.grouped_gaps (P4.Slices.sep hs)) cov (List.mem_map_of_mem hB) i).mpr ⟨hi,hbi⟩⟩

theorem block_pos (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (ha : a ∈ finals L p x (permanents x.P w))
    {bs : List (Block d)} (hbs : bs ∈ D4.group L.block.g a a.work [])
    {B : Block d} (hB : B ∈ bs) :
    1 ≤ altAgy.degTotal ((D4.restrictSource a.src B.span).degree p.R) := by
  have hpos := card_pos.mpr (block_site hd hr hg ha hbs hB)
  change a ∈ P3.layer L p x w (rounds L p x (permanents x.P w)) at ha
  have hmem := altAgy.restrict_mem (P3.layer_reach p x L w ha).1 B.span
  have hle := altCodex2.support_le hr hmem
  change 1 ≤ altCodex2.degree p.R (D4.restrictSource a.src B.span)
  omega

theorem part_pos (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {c : List (Part d x.t)} (hc : c ∈ D8.placements L p x w)
    {I : Part d x.t} (hI : I ∈ c) :
    1 ≤ altAgy.degTotal I.intrinsic := by
  obtain ⟨a,ha,bs,hbs,B,hB,_,_,hint⟩ := altAgy.extract_placement hc hI
  rw [hint]
  exact block_pos hd hr hg ha hbs hB


end CritFPTAS.CA1V2J.P16.P16K3.WallDegreeLocal
end
