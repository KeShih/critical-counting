import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P21_Single

/-!
# P21. Gaps in a retained grouping

Insertions must clear the actual work list. Every obstacle site that
was absent at initialization is in a paid wall, even when the obstacle
extends farther than the wall. D4 exposes these paid sites in its slices.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P21.Gap
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D2 D3 D4 P3 P3.Barrier
open SC.Phi.N.lemmaB_inj_aux CritFPTAS.CA1V2J.P21.Path SourceCut Slice
open private P4.Has P4.Ob P4.region P4.loc P4.at_ob P4.has_loc P4.sep_work
  P4.cover_spans P4.contains_of_cover P4.Account P4.accounts P4.Account.inside
  P4.Account.cover P4.Account.paid P4.slice_flat P4.Slices P4.Slices.cover P4.Slices.sep
  P4.Slices.ord P4.piece_bounds P4.piece_gap P4.grouped_slices P4.Gap P4.wall_slices
  P4.Slices.parent from CritFPTAS.CA1V2_P4
open private P12.wall_open from CritFPTAS.CA1V2_P12_Group
set_option maxHeartbeats 500000
variable {d t g i : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {a : Replay d t} {r : Move d} {ys : List (Item d)} {bs : List (Block d)}

private theorem step (hd : 2 ≤ d) (hg : 2 ≤ g) (hi : SC.Phi.Inv g a.work)
    (hr : r ∈ moves g a.work) (ht : i ≤ t)
    (ho : P4.Ob r.work i) : P4.Ob a.work i ∨ P4.Has (r.walls g t a.walls) i := by
  by_cases hold : P4.Ob a.work i
  · exact Or.inl hold
  right
  let l : Layer d := ⟨a.work,fun _ _ => 0,[]⟩
  have hv : Coordinates.Valid {a.src with centered := ∅} l :=
    ⟨fun _ _ _ _ _ _ => rfl,by simp,by simp [l]⟩
  have hw := (focus_spec (Coordinates.move_focus (l := l) hr).1).1
  change a.work = _ at hw
  obtain ⟨_,_,hleft,hright⟩ := (Coordinates.result_move hd hg hi hv hr).1
  obtain ⟨y,hy,hh⟩ := ho
  have he : y = r.result := by
    by_contra hn
    apply hold
    refine ⟨y,?_,hh⟩
    rw [hw]
    cases hl : jLE r.events <;> cases hr' : jRE r.events <;>
      simp [Move.work,wrap,hl,hr',hn] at hy <;> simp only [List.mem_append,List.mem_cons] <;>
      tauto
  subst y
  obtain ⟨hob,hy'⟩ := P4.at_ob.mp hh
  rw [Move.walls,if_pos hob]
  apply P4.cover_spans _ _ ht
  refine mem_biUnion.mpr ⟨r.hull,List.mem_toFinset.mpr List.mem_cons_self,?_⟩
  have hl : r.left ∈ a.work := by rw [hw]; simp
  have hr' : r.right ∈ a.work := by rw [hw]; simp
  change i ∈ Icc r.result.lo r.result.hi at hy'
  rw [mem_Icc] at hy' ⊢
  constructor
  · simp only [Move.hull,Bool.and_eq_true]; split
    · rename_i hj
      have he := hleft hj.1
      by_contra hn
      exact hold ⟨_,hl,P4.at_ob.mpr ⟨hj.2,mem_Icc.mpr ⟨by change r.left.lo ≤ i; omega,
        le_of_not_ge hn⟩⟩⟩
    · exact hy'.1
  · simp only [Move.hull,Bool.and_eq_true]; split
    · rename_i hj
      have he := hright hj.1
      by_contra hn
      exact hold ⟨_,hr',P4.at_ob.mpr ⟨hj.2,mem_Icc.mpr ⟨le_of_not_ge hn,
        by change i ≤ r.right.hi; omega⟩⟩⟩
    · exact hy'.2

private theorem origin (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {n : ℕ} {a : Replay d x.t} (ha : a ∈ layer L p x w n) (ht : i ≤ x.t)
    (ho : P4.Ob a.work i) :
    P4.Ob (start L p x (permanents x.P w) a.src).work i ∨ P4.Has a.walls i := by
  induction n generalizing a with
  | zero =>
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp ha
    exact Or.inl ho
  | succ n ih =>
    rw [layer_succ] at ha
    obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp ha
    unfold reduce at h
    split at h
    · obtain ⟨⟨r,j⟩,hj,rfl⟩ := List.mem_map.mp h
      have hm : r ∈ moves L.block.g b.work :=
        List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hj)
      rcases step hd hg (layer_valid p x L w hr hg hb).1 hm ht ho with h|h
      · rcases ih hb h with h|h
        · exact Or.inl h
        right
        change P4.Has (r.walls L.block.g x.t b.walls) i
        unfold Move.walls
        split
        · obtain ⟨z,hz,hi⟩ := h
          exact P4.cover_spans _ (mem_biUnion.mpr
            ⟨z,List.mem_toFinset.mpr (List.mem_cons_of_mem _ hz),hi⟩) ht
        · exact h
      · exact Or.inr h
    · obtain rfl := List.mem_singleton.mp h
      exact ih hb ho


private def Visible (a : Replay d t) (i : ℕ) (ys : List (Item d)) : Prop :=
  ∃ y ∈ ys, i ∈ Icc y.lo y.hi ∧ (isOb y = false ∨ P4.Has a.walls i)

private theorem visible_app {zs : List (Item d)} :
    Visible a i (ys ++ zs) ↔ Visible a i ys ∨ Visible a i zs := by
  simp [Visible,or_and_right,exists_or]

private theorem visible_cons {y : Item d} :
    Visible a i (y :: ys) ↔ Visible a i [y] ∨ Visible a i ys := by
  exact visible_app (ys := [y])

private theorem visible_has (h : Visible a i ys) : P4.Has (ys.map P4.loc) i := by
  obtain ⟨y,hy,h,_⟩ := h
  exact P4.has_loc.mpr ⟨_,hy,h⟩

private theorem has_app {zs : List (Item d)} :
    P4.Has ((ys ++ zs).map P4.loc) i ↔ P4.Has (ys.map P4.loc) i ∨ P4.Has (zs.map P4.loc) i := by
  simp [P4.Has,or_and_right,exists_or]

private theorem paid {R : ℕ} (hg : 1 ≤ g) (ha : SC.Phi.Inv g a.work)
    (hc : P4.Account R a) {lo hi : ℕ} {att : List (SC.Phi.Rec d)}
    (hy : .ob lo hi att ∈ a.work) (ht : hi ≤ t)
    (h : Visible a i [.ob lo hi att]) (stop : Bool) :
    P4.Has (((wallSpans g a lo hi stop).map (sliceItem att)).map P4.loc) i := by
  obtain ⟨y,hy',h₁,h₂⟩ := h
  rw [List.mem_singleton.mp hy'] at h₁ h₂
  obtain ⟨z,hz,hzi⟩ := h₂.resolve_left (by simp [isOb])
  have he := P4.contains_of_cover hg (P4.sep_work ha) (List.mem_map_of_mem hy) h₁ hzi
    (fun j hj => by
      obtain ⟨v,hv,h⟩ := P4.Account.inside hc _ ⟨z,hz,hj⟩
      exact P4.has_loc.mpr ⟨v,hv,(P4.at_ob.mp h).2⟩)
  let Y := (a.walls.filter (enclosed (lo,hi))).toFinset.biUnion fun z => Icc z.1 z.2
  have hm : i ∈ Y := mem_biUnion.mpr ⟨z,List.mem_toFinset.mpr
    (List.mem_filter.mpr ⟨hz,decide_eq_true he⟩),hzi⟩
  have hm' : i ∈ (if stop then insert lo Y else Y) := by split <;> simp [hm]
  obtain ⟨u,hu,hu'⟩ := P4.cover_spans g hm' ((mem_Icc.mp h₁).2.trans ht)
  exact P4.has_loc.mpr ⟨_,List.mem_map.mpr ⟨u,hu,rfl⟩,hu'⟩

private theorem grouped {R : ℕ} (hg : 1 ≤ g) (ha : SC.Phi.Inv g a.work)
    (ht : ∀ y ∈ a.work, y.hi ≤ t) (hc : P4.Account R a)
    {ws : List (WWord d)} (hs : ys ⊆ a.work) (hb : bs ∈ group g a ys ws)
    (h : Visible a i (ws.map Item.wd ++ ys)) :
    P4.Has ((bs.flatMap Block.work).map P4.loc) i := by
  induction ys generalizing ws bs with
  | nil =>
    cases ws <;> simp [group] at hb
    simp [Visible] at h
  | cons y ys ih =>
    have hy := hs List.mem_cons_self
    have hs' : ys ⊆ a.work := fun _ hz => hs (List.mem_cons_of_mem _ hz)
    cases y with
    | ob lo hi att =>
      rw [group] at hb
      obtain ⟨bs',hb',rfl⟩ := List.mem_map.mp hb
      rw [List.flatMap_append,P4.slice_flat g a lo hi att ws ((ha.lohi _ hy).trans (ht _ hy)),
        has_app,has_app]
      rw [visible_app,visible_cons] at h
      rcases h with h|h|h
      · exact Or.inl (Or.inl (visible_has h))
      · exact Or.inl (Or.inr (paid hg ha hc hy (ht _ hy) h _))
      · exact Or.inr (ih hs' hb' h)
    | wd u =>
      rw [group] at hb
      split at hb
      · contradiction
      have close (h' : bs ∈ (group g a ys []).map (⟨ws,.wd u⟩ :: ·)) :
          P4.Has ((bs.flatMap Block.work).map P4.loc) i := by
        obtain ⟨bs',hb',rfl⟩ := List.mem_map.mp h'
        rw [List.flatMap_cons,has_app]
        rw [visible_app,visible_cons] at h
        rcases h with h|h|h
        · exact Or.inl (has_app.mpr (Or.inl (visible_has h)))
        · exact Or.inl (has_app.mpr (Or.inr (visible_has h)))
        · exact Or.inr (ih hs' hb' h)
      split at hb
      · rcases List.mem_append.mp hb with hb|hb
        · exact close hb
        · exact ih hs' hb (by simpa)
      · exact close hb


section Separation
variable {A E : ℕ}

def Away (A E : ℕ) (b : Block d) : Prop := b.span.2 ≤ A ∨ E ≤ b.span.1

private theorem group_away {R : ℕ} (hg : 1 ≤ g) (ha : SC.Phi.Inv g a.work)
    (ht : ∀ y ∈ a.work, y.hi ≤ t) (hc : P4.Account R a)
    (hb : bs ∈ group g a a.work []) (hb' : ∀ b ∈ bs, Away A E b)
    (hh : P4.Has ((bs.flatMap Block.work).map P4.loc) i) : i ≤ A ∨ E ≤ i := by
  obtain ⟨hs,_⟩ := P4.grouped_slices hg ha ht hc (ws := []) (xs := a.work)
    (by simp) (by simp) (P3.separated ha.gap ha.lohi) hb
  obtain ⟨y,hy,hi⟩ := P4.has_loc.mp hh
  obtain ⟨b,hb,hy'⟩ := List.mem_flatMap.mp hy
  have h := P4.piece_bounds (P4.piece_gap (P4.Slices.sep hs) hb)
    (fun z hz => P4.Slices.ord hs z (List.mem_flatMap.mpr ⟨b,hb,hz⟩)) hy'
  change i ∈ Icc y.lo y.hi at hi
  rw [mem_Icc] at hi
  exact (hb' b hb).imp (fun he => hi.2.trans (h.2.trans he))
    (fun he => he.trans (h.1.trans hi.1))

theorem bounded (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) {a : Replay d x.t} {n : ℕ}
    (ha : a ∈ layer L p x w n) : ∀ y ∈ a.work, y.hi ≤ x.t := by
  have hi := (layer_valid p x L w hr hg ha).1
  have hp := P3.separated hi.gap hi.lohi
  obtain ⟨z,hz,_,he⟩ := (layer_protected p x L w hr hg ha).last
  obtain ⟨l,hl⟩ := List.getLast?_eq_some_iff.mp hz
  have hzo := hi.lohi z (by rw [hl]; simp)
  intro y hy
  rw [hl] at hy hp
  rcases List.mem_append.mp hy with hy|hy
  · have := (List.pairwise_append.mp hp).2.2 y hy z List.mem_cons_self
    omega
  · rw [List.mem_singleton.mp hy,he]

theorem clear_work (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {a : Replay d x.t} {n : ℕ} (ha : a ∈ layer L p x w n)
    (he : A + L.block.g < E) (hp : ∀ j ∈ P3.Cut.blockers x.t (permanents x.P w), j ≤ A ∨ E ≤ j)
    (hb : bs ∈ group L.block.g a a.work []) (hb' : ∀ b ∈ bs, Away A E b) :
    ∀ y ∈ a.work, Clear A E x.t y := by
  have hi := (layer_valid p x L w hr hg ha).1
  have ht := bounded hr hg ha
  have hc := P4.accounts hd p x L w hr hg ha
  have hg' : 1 ≤ L.block.g := by omega
  have h₁ (j : ℕ) (h : Visible a j a.work) : j ≤ A ∨ E ≤ j :=
    group_away hg' hi ht hc hb hb' (grouped hg' hi ht hc (ws := []) (by simp) hb h)
  have h₂ (j) (hj : j ∈ support p.R a.src ∪ P3.Cut.blockers x.t (permanents x.P w)) :
      j ≤ A ∨ E ≤ j := by
    rcases mem_union.mp hj with hj|hj
    · obtain ⟨y,hy,hy'⟩ := P4.has_loc.mp (P4.Account.cover hc _ hj)
      refine h₁ _ ⟨y,hy,hy',?_⟩
      cases ho : isOb y
      · exact Or.inl rfl
      · exact Or.inr (P4.Account.paid hc _ hj ⟨y,hy,P4.at_ob.mpr ⟨ho,hy'⟩⟩)
    · exact hp _ hj
  have h₃ (j) (hj : j ≤ x.t) (ho : P4.Ob a.work j) : j ≤ A ∨ E ≤ j := by
    rcases origin hd hr hg ha hj ho with h|h
    · obtain ⟨y,hy,hy'⟩ := h
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
      have hm : j ∈ Icc z.1 z.2 := by
        simp only [item] at hy'
        split at hy'
        · contradiction
        · exact mem_Icc.mpr hy'
      obtain ⟨_,l,hl,u,hu,h₁,h₂',h₃⟩ := mem_filter.mp ((P3.mem_spans.mp hz).fill hm)
      have := h₂ l hl
      have := h₂ u hu
      omega
    · obtain ⟨y,hy,hy'⟩ := ho
      exact h₁ _ ⟨y,hy,(P4.at_ob.mp hy').2,Or.inr h⟩
  intro y hy
  have h₄ (j) (hj : j ∈ Icc y.lo y.hi) : j ≤ A ∨ E ≤ j := by
    cases ho : isOb y
    · exact h₁ _ ⟨y,hy,hj,Or.inl ho⟩
    · exact h₃ _ ((mem_Icc.mp hj).2.trans (ht _ hy)) ⟨y,hy,P4.at_ob.mpr ⟨ho,hj⟩⟩
  have ho := hi.lohi _ hy
  by_cases h : y.hi ≤ A
  · exact Or.inl h
  have := h₄ (max (A+1) y.lo) (mem_Icc.mpr ⟨by omega,by omega⟩)
  exact Or.inr ⟨by omega,ht _ hy⟩

end Separation


section Split
variable {A E R : ℕ} {ws : List (WWord d)} {U V : List (Block d)}
  {l v : List (Item d)}

private theorem split_work (ha : A + g < E)
    (hp : ys.Pairwise (fun i j => i.hi + g < j.lo)) (ho : ∀ y ∈ ys, y.lo ≤ y.hi)
    (h : ∀ i ∈ ys, Clear A E t i) :
    ∃ l v, ys = l ++ v ∧ (∀ i ∈ l, Left A i) ∧ ∀ i ∈ v, Right E t i := by
  induction ys with
  | nil => exact ⟨[],[],rfl,by simp,by simp⟩
  | cons y ys ih =>
    obtain ⟨hy,hys⟩ := List.forall_mem_cons.mp h
    obtain ⟨hy',ho⟩ := List.forall_mem_cons.mp ho
    obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp hp
    rcases hy with hy|hy
    · obtain ⟨l,v,rfl,hl,hv⟩ := ih h₂ ho hys
      exact ⟨y :: l,v,rfl,List.forall_mem_cons.mpr ⟨hy,hl⟩,hv⟩
    · refine ⟨[],_,rfl,by simp,List.forall_mem_cons.mpr ⟨hy,fun i hi => ?_⟩⟩
      apply (hys _ hi).resolve_left
      have := h₁ _ hi
      have := ho _ hi
      have := hy.1
      unfold Left
      omega

private theorem terminal_wall (hg : 1 ≤ g) (ha : SC.Phi.Inv g a.work)
    (ht : ∀ y ∈ a.work, y.hi ≤ t) (hc : P4.Account R a)
    {lo hi : ℕ} {att : List (SC.Phi.Rec d)} (hy : .ob lo hi att ∈ a.work)
    (b : Block d) (hb : b ∈ wallBlocks g a lo hi att ws) :
    lo ≤ b.span.2 ∧ b.span.2 ≤ hi := by
  obtain ⟨z,hz,he⟩ : ∃ z ∈ wallSpans g a lo hi (!ws.isEmpty), sliceItem att z = b.terminal := by
    unfold wallBlocks at hb
    split at hb
    · contradiction
    rename_i z zs he
    rw [he]
    rcases List.mem_cons.mp hb with rfl|hb
    · exact ⟨z,List.mem_cons_self,rfl⟩
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hb
    exact ⟨u,List.mem_cons_of_mem _ hu,rfl⟩
  have hs := P4.wall_slices hg ha ht hc hy (!ws.isEmpty)
  have hm : b.terminal ∈ (wallSpans g a lo hi (!ws.isEmpty)).map (sliceItem att) :=
    List.mem_map.mpr ⟨z,hz,he⟩
  obtain ⟨y,hy,hy'⟩ := P4.Slices.parent hs _ hm
  rw [List.mem_singleton.mp hy] at hy'
  exact ⟨hy'.1.trans (P4.Slices.ord hs _ hm),hy'.2⟩

private theorem right_end (hg : 1 ≤ g) (ha : SC.Phi.Inv g a.work)
    (ht : ∀ y ∈ a.work, y.hi ≤ t) (hc : P4.Account R a)
    (hs : ys ⊆ a.work) (hv : ∀ y ∈ ys, Right E t y) (hb : bs ∈ group g a ys ws) :
    ∀ b ∈ bs, E ≤ b.span.2 := by
  induction ys generalizing bs ws with
  | nil => cases ws <;> simp [group] at hb; simp [hb]
  | cons y ys ih =>
    have hy := hs List.mem_cons_self
    obtain ⟨hy',hv'⟩ := List.forall_mem_cons.mp hv
    have rest {bs : List (Block d)} {ws : List (WWord d)} (h : bs ∈ group g a ys ws) :=
      ih (fun _ hz => hs (List.mem_cons_of_mem _ hz)) hv' h
    cases y with
    | ob lo hi att =>
      rw [group] at hb
      obtain ⟨rs,hrs,rfl⟩ := List.mem_map.mp hb
      intro b h
      rcases List.mem_append.mp h with h|h
      · exact hy'.1.trans (terminal_wall hg ha ht hc hy b h).1
      · exact rest hrs _ h
    | wd u =>
      have close (h : bs ∈ (group g a ys []).map (⟨ws,.wd u⟩ :: ·)) :
          ∀ b ∈ bs, E ≤ b.span.2 := by
        obtain ⟨rs,hrs,rfl⟩ := List.mem_map.mp h
        exact List.forall_mem_cons.mpr ⟨hy'.1.trans (ha.lohi _ hy),rest hrs⟩
      rw [group] at hb
      split at hb
      · contradiction
      split at hb
      · exact (List.mem_append.mp hb).elim close (fun h => rest h)
      · exact close hb

private theorem pending_start {u : WWord d} (ht : ∀ y ∈ ys, y.lo ≤ t)
    (h : bs ∈ group g a ys (u :: ws)) :
    ∃ b ∈ bs, b.span.1 = u.s := by
  induction ys generalizing ws bs with
  | nil => simp [group] at h
  | cons y ys ih =>
    obtain ⟨hy,ht'⟩ := List.forall_mem_cons.mp ht
    cases y with
    | ob lo hi att =>
      rw [group] at h
      obtain ⟨rs,_,rfl⟩ := List.mem_map.mp h
      obtain ⟨b,bs,he,hb⟩ := P12.wall_open (g := g) (a := a) (hi := hi) (att := att)
        (ws := u :: ws) (show lo ≤ t from hy) (by simp)
      rw [he]
      exact ⟨b,by simp,by simp [Block.span,hb]⟩
    | wd w =>
      have close (hc : bs ∈ (group g a ys []).map (⟨u :: ws,.wd w⟩ :: ·)) :
          ∃ b ∈ bs, b.span.1 = u.s := by
        obtain ⟨_,_,rfl⟩ := List.mem_map.mp hc
        exact ⟨_,List.mem_cons_self,rfl⟩
      rw [group] at h
      split at h
      · contradiction
      split at h
      · exact (List.mem_append.mp h).elim close (fun h => ih ht' h)
      · exact close h

private theorem cut_left {T W : List (Block d)}
    (h : T ++ W = U ++ V) (hl : ∀ b ∈ T, b.span.2 ≤ A) (hr : ∀ b ∈ V, A < b.span.2) :
    ∃ U', U = T ++ U' ∧ W = U' ++ V := by
  rcases List.append_eq_append_iff.mp h with h|⟨_|⟨b,bs⟩,he,h⟩
  · exact h
  · exact ⟨[],by simpa using he.symm,by simpa using h.symm⟩
  · rw [he] at hl
    rw [h] at hr
    have h₁ := hl b (by simp)
    have h₂ := hr b (by simp)
    omega


private theorem split_group (hg : 1 ≤ g) (ha : SC.Phi.Inv g a.work)
    (ht : ∀ y ∈ a.work, y.hi ≤ t) (hc : P4.Account R a) (he : A < E)
    (hs : l ++ v ⊆ a.work) (hl : ∀ i ∈ l, Left A i) (hv : ∀ i ∈ v, Right E t i)
    (hu : ∀ b ∈ U, b.span.2 ≤ A) (hw : ∀ b ∈ V, E ≤ b.span.1 ∧ E ≤ b.span.2)
    (hws : ∀ u ∈ ws, u.s ≤ A)
    (h : U ++ V ∈ group g a (l ++ v) ws) :
    U ∈ group g a l ws ∧ V ∈ group g a v [] := by
  induction l generalizing ws U with
  | nil =>
    simp only [List.nil_append] at hs h
    have hr := right_end hg ha ht hc hs hv h
    cases U with
    | cons b U =>
      have := hu b List.mem_cons_self
      have := hr b (by simp)
      omega
    | nil =>
      cases ws with
      | nil => exact ⟨by simp [group],h⟩
      | cons u ws =>
        obtain ⟨b,hb,hb'⟩ := pending_start
          (fun y hy => (ha.lohi _ (hs hy)).trans (ht _ (hs hy))) h
        have := hws u List.mem_cons_self
        have := (hw b hb).1
        omega
  | cons y l ih =>
    obtain ⟨hy,hl⟩ := List.forall_mem_cons.mp hl
    rw [List.cons_append] at hs h
    have hmem := hs List.mem_cons_self
    have rest {ws : List (WWord d)} {U : List (Block d)}
        (hu : ∀ b ∈ U, b.span.2 ≤ A) (hw : ∀ u ∈ ws, u.s ≤ A)
        (h : U ++ V ∈ group g a (l ++ v) ws) :=
      ih (fun _ hz => hs (List.mem_cons_of_mem _ hz)) hl hu hw h
    have hV (b) (hb : b ∈ V) := he.trans_le (hw b hb).2
    cases y with
    | ob lo hi att =>
      rw [group] at h
      obtain ⟨rs,hrs,heq⟩ := List.mem_map.mp h
      obtain ⟨us,hu',rfl⟩ := cut_left heq
        (fun b hb => (terminal_wall hg ha ht hc hmem b hb).2.trans hy) hV
      subst U
      obtain ⟨h₁,h₂⟩ := rest (fun b hb => hu b (List.mem_append_right _ hb)) (by simp) hrs
      rw [group]
      exact ⟨List.mem_map.mpr ⟨us,h₁,rfl⟩,h₂⟩
    | wd u =>
      rw [group] at h ⊢
      split at h
      · contradiction
      rename_i hn
      rw [if_neg hn]
      have close (h : U ++ V ∈ (group g a (l ++ v) []).map (⟨ws,.wd u⟩ :: ·)) :
          U ∈ (group g a l []).map (⟨ws,.wd u⟩ :: ·) ∧ V ∈ group g a v [] := by
        obtain ⟨rs,hrs,heq⟩ := List.mem_map.mp h
        obtain ⟨us,hu',rfl⟩ := cut_left (T := [⟨ws,.wd u⟩]) (W := rs) heq
          (by intro b hb; rw [List.mem_singleton.mp hb]; exact hy) hV
        subst U
        obtain ⟨h₁,h₂⟩ := rest (fun b hb => hu b (List.mem_append_right _ hb)) (by simp) hrs
        exact ⟨List.mem_map.mpr ⟨us,h₁,rfl⟩,h₂⟩
      split at h
      · rename_i hd
        rw [if_pos hd]
        rcases List.mem_append.mp h with h|h
        · obtain ⟨h₁,h₂⟩ := close h
          exact ⟨List.mem_append_left _ h₁,h₂⟩
        · have ht' : ∀ z ∈ ws ++ [u], z.s ≤ A := by
            intro z hz
            rcases List.mem_append.mp hz with hz|hz
            · exact hws _ hz
            rw [List.mem_singleton.mp hz]
            exact (ha.lohi _ hmem).trans hy
          obtain ⟨h₁,h₂⟩ := rest hu ht' h
          exact ⟨List.mem_append_right _ h₁,h₂⟩
      · rename_i hd
        rw [if_neg hd]
        exact close h

end Split


section Admission

variable {U V : List (Block d)} {B : Block d}

def Fits (g : ℕ) (P : Finset ℕ) (U : List (Block d)) (B : Block d) (V : List (Block d)) :=
  (∀ n ∈ P, n + g < B.span.1 ∨ B.span.2 + g < n) ∧
  (∀ b ∈ U, b.span.2 + g < B.span.1) ∧
  (∀ b ∈ V, B.span.2 + g < b.span.1)

private theorem single_region (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hk : D4.kind B.terminal ≠ .wall) (k : Grouped L p x ∅ [B]) :
    Region L.block.g x.t ∅ (guardAt 0) B (guardAt x.t) := by
  obtain ⟨z,hz⟩ := recover_single hd hr hg k.property.1 hk k.property.2
  have ha := final_mem z.val.property.1
  change _ ∈ P23.sentinel L p x (rounds L p x ∅) at ha
  have hi := (P23.sentinel_valid L p x hr hg ha).1
  have hp := P23.sentinel_protected L p x hr hg ha
  have hf := done_mem z.val.property.1
  have he := z.val.property.2.1.trans (List.append_assoc _ _ _)
  rw [he] at hi hp hf
  exact Slice.region hg hk hi hp hf

theorem room (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hk : D4.kind B.terminal ≠ .wall)
    (j : Grouped L p x (permanents x.P w) (U ++ V)) (k : Grouped L p x ∅ [B])
    (h : Fits L.block.g (permanents x.P w) U B V) :
    Room L p x (permanents x.P w) U B V j.val := by
  let P := permanents x.P w
  let a := replayAt L p x P j.val
  let A := B.span.1 - L.block.g - 1
  let E := B.span.2 + L.block.g + 1
  have hr' := single_region hd hr hg hk k
  have h₀ := hr'.zone.west
  have h₁ := hr'.zone.middle
  have h₂ : E ≤ x.t := hr'.zone.bound
  have he : A + L.block.g < E := by unfold A E; omega
  obtain ⟨hp,hu,hw⟩ := h
  have hp' (i) (hi : i ∈ P3.Cut.blockers x.t P) : i ≤ A ∨ E ≤ i := by
    simp only [P3.Cut.blockers,mem_insert] at hi
    rcases hi with rfl|rfl|hi
    · exact Or.inl (Nat.zero_le _)
    · exact Or.inr h₂
    · have := hp _ hi
      unfold A E
      omega
  have ha : a ∈ layer L p x w (rounds L p x P) := final_mem j.property.1
  have hb : U ++ V ∈ group L.block.g a a.work [] := j.property.2
  have hU (b) (hb : b ∈ U) : b.span.2 ≤ A := by have := hu _ hb; unfold A; omega
  have hV (b) (hb : b ∈ V) : E ≤ b.span.1 := hw _ hb
  have hclear := clear_work hd hr hg ha he hp' hb (fun _ h =>
    (List.mem_append.mp h).imp (hU _) (hV _))
  have hi := (layer_valid p x L w hr hg ha).1
  have hgap := P3.separated hi.gap hi.lohi
  have ht := bounded hr hg ha
  have hc := P4.accounts hd p x L w hr hg ha
  have hg' : 1 ≤ L.block.g := by omega
  obtain ⟨hs,_⟩ := P4.grouped_slices hg' hi ht hc (ws := []) (xs := a.work)
    (by simp) (by simp) hgap hb
  have hV' (b) (hb : b ∈ V) : E ≤ b.span.1 ∧ E ≤ b.span.2 := by
    have hb' : b ∈ U ++ V := List.mem_append_right _ hb
    have ho (y) (hy : y ∈ b.work) := P4.Slices.ord hs _ (List.mem_flatMap.mpr ⟨b,hb',hy⟩)
    have hm : b.terminal ∈ b.work := by simp [Block.work]
    have h := P4.piece_bounds (P4.piece_gap (P4.Slices.sep hs) hb') ho hm
    exact ⟨hV _ hb,(hV _ hb).trans (h.1.trans (ho _ hm))⟩
  obtain ⟨l,v,hwork,hl,hv⟩ := split_work he hgap hi.lohi hclear
  have hlast : v ≠ [] := by
    obtain ⟨y,hy,_,hy'⟩ := (layer_protected p x L w hr hg ha).last
    have hm := List.mem_of_getLast? hy
    rw [hwork] at hm
    intro hn
    rw [hn,List.append_nil] at hm
    have : y.hi ≤ A := hl y hm
    omega
  have hd₁ : unfinishedAny (l ++ v) = false := hwork ▸
    (show unfinishedAny a.work = false from done_mem j.property.1)
  have hd₂ := hr'.done
  have hz : Region L.block.g x.t P l B v := by
    refine ⟨hr'.zone,?_,hl,hr'.mid,hv,hlast,hr'.free,?_⟩
    · intro i him
      exact (hp' i (by simp [P3.Cut.blockers,him])).imp_right
        (fun h => ⟨h,perm_bound x w _ him⟩)
    · simp [unfinishedAny] at hd₁ hd₂ ⊢
      tauto
  rw [hwork] at hb
  exact ⟨l,v,hz,hwork,split_group hg' hi ht hc (by omega : A < E)
    (by rw [hwork]; exact List.Subset.refl _) hl hv hU hV' (by simp) hb⟩


/-- With a gap on the retained pads and the permanent set, every pair
of actual branches can be joined. There is no auxiliary work condition
on the right side of this equivalence. -/
theorem factor_fits (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hk : D4.kind B.terminal ≠ .wall) (h : Fits L.block.g (permanents x.P w) U B V) :
    let P := permanents x.P w
    ∃ e : Grouped L p x P (U ++ B :: V) ≃ Grouped L p x P (U ++ V) × Grouped L p x ∅ [B],
      ∀ i, Slice.Cut L p x P B i.val (e i).1.val (e i).2.val := by
  let P := permanents x.P w
  let eq : Exterior L p x P U B V × Grouped L p x ∅ [B] ≃
      Grouped L p x P (U ++ V) × Grouped L p x ∅ [B] :=
    { toFun := fun z => (z.1.val,z.2)
      invFun := fun z => (⟨z.1,room hd hr hg hk z.1 z.2 h⟩,z.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  obtain ⟨e,he⟩ := Slice.factor hd hr hg hk w U V
  exact ⟨e.trans eq,he⟩

end Admission

end CritFPTAS.CA1V2J.P21.Gap
end
