import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P7_Stretches
import CritFPTAS.CA1V2_P7_Rows
import CritFPTAS.SCPlaceN_b22_stretch_invar

/-!
# P7. First marks in a split replay

An unused obstacle may have no emitted record. At every layer its
leftmost site is either permanent or paid. This is sufficient for a
directional row on the left to see the same first mark on both sides
of the stretch expansion.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P7.Stretch
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D2 D3 D4 P3 P3.Barrier
open SC.Phi.N SC.Phi.N.lemmaB_inj_aux
open private P4.Has P4.region P4.loc P4.at_ob P4.Ob P4.cover_spans P4.accounts
  P4.Account P4.Account.paid P4.Account.inside P4.contains_of_cover P4.sep_work
  P4.slice_flat P4.has_loc P4.terminal_eq P4.stretch_eq P4.grouped_slices P4.Closed
  from CritFPTAS.CA1V2_P4
open private P5.wall_bounds from CritFPTAS.CA1V2_P5
open private P6.pivot_bounds from CritFPTAS.CA1V2_P6

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {d t g i : ℕ} {a : Replay d t} {r : Move d} {y : Item d}
  {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}

/-- Adapt the hull argument of P4.step_account and P21.Gap.step to
the left endpoint itself, including the case of a left join. -/
private theorem new_left (hd : 2 ≤ d) (hg : 2 ≤ g) (hi : SC.Phi.Inv g a.work)
    (hn : SC.Phi.Inv g r.work) (hr : r ∈ moves g a.work)
    (hy : y ∈ r.work) (ho : isOb y = true) (ht : y.lo ≤ t) :
    (∃ z ∈ a.work, isOb z = true ∧ y.lo = z.lo) ∨ P4.Has (r.walls g t a.walls) y.lo := by
  let l : Layer d := ⟨a.work,fun _ _ => 0,[]⟩
  have hv : Coordinates.Valid {a.src with centered := ∅} l :=
    ⟨fun _ _ _ _ _ _ => rfl,by simp,by simp [l]⟩
  have hw := (focus_spec (Coordinates.move_focus (l := l) hr).1).1
  change a.work = _ at hw
  by_cases he : y = r.result
  · subst y
    by_cases hL : (jLE r.events && isOb r.left) = true
    · obtain ⟨hj,hb⟩ := (Bool.and_eq_true ..).mp hL
      exact Or.inl ⟨_,by rw [hw]; simp,hb,(Coordinates.result_move hd hg hi hv hr).1.2.2.1 hj⟩
    right
    have hord : r.hull.1 ≤ r.hull.2 := by
      cases hh : r.result with
      | wd => simp [hh,isOb] at ho
      | ob => exact (Coordinates.hull_ok (l := l) hi hr hn hh).1
    have hl : r.hull.1 = r.result.lo := by simp only [Move.hull,if_neg hL]
    rw [Move.walls,if_pos ho]
    apply P4.cover_spans _ _ ht
    exact mem_biUnion.mpr ⟨r.hull,List.mem_toFinset.mpr List.mem_cons_self,
      mem_Icc.mpr ⟨hl.le,hl.symm.le.trans hord⟩⟩
  · left
    refine ⟨y,?_,ho,rfl⟩
    rw [hw]
    cases hl : jLE r.events <;> cases hr' : jRE r.events <;>
      simp [Move.work,wrap,hl,hr',he] at hy <;> simp only [List.mem_append,List.mem_cons] <;>
      tauto

private theorem left_paid (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {n : ℕ} {b : Replay d x.t} (ha : b ∈ layer L p x w n) :
    ∀ y ∈ b.work, isOb y = true → y.lo ≤ x.t →
      y.lo ∈ permanents x.P w ∨ P4.Has b.walls y.lo := by
  induction n generalizing b with
  | zero =>
    have hac := P4.accounts hd p x L w hr hg ha
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
    intro y hy ho ht
    let S := insert 0 (insert x.t (permanents x.P w))
    have hp : ∀ i ∈ S, i ≤ x.t := by
      intro i hi
      rcases mem_insert.mp hi with rfl|hi
      · exact Nat.zero_le _
      rcases mem_insert.mp hi with h|hi
      · exact h.le
      · exact perm_bound x w _ hi
    have hU : ∀ i ∈ support p.R s ∪ S, i ≤ x.t := fun i h =>
      (mem_union.mp h).elim (support_bound hs i) (hp i)
    change y ∈ (spans L.block.g x.t (support p.R s ∪ S)).map (item p.R s S) at hy
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hy
    have h := mem_spans.mp hu
    have hy : (item p.R s S u).lo = u.1 := by unfold item; split <;> rfl
    rw [hy]
    rcases mem_union.mp (h.ends hU).1 with hs'|hp'
    · right
      apply P4.Account.paid hac _ hs'
      refine ⟨item p.R s S u,List.mem_map.mpr ⟨u,hu,rfl⟩,P4.at_ob.mpr ⟨ho,?_⟩⟩
      change u.1 ∈ Icc (item p.R s S u).lo (item p.R s S u).hi
      unfold item
      split <;> exact mem_Icc.mpr ⟨le_rfl,h.ord⟩
    · left
      have he := SCB25.mem_permBare_ends x.P w
      exact (mem_insert.mp hp').elim (fun e => e.symm ▸ he.1)
        (fun h => (mem_insert.mp h).elim (fun e => e.symm ▸ he.2) id)
  | succ n ih =>
    have hn := (layer_valid p x L w hr hg ha).1
    rw [layer_succ] at ha
    obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp ha
    unfold reduce at h
    split at h
    · obtain ⟨⟨r,j⟩,hj,rfl⟩ := List.mem_map.mp h
      have hm : r ∈ moves L.block.g b.work :=
        List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hj)
      intro y hy ho ht
      rcases new_left hd hg (layer_valid p x L w hr hg hb).1 hn hm hy ho ht with
        ⟨z,hz,ho',he⟩ | hpaid
      · rw [he]
        rcases ih hb z hz ho' (he ▸ ht) with h|h
        · exact Or.inl h
        right
        change P4.Has (r.walls L.block.g x.t b.walls) z.lo
        unfold Move.walls
        split
        · obtain ⟨u,hu,hu'⟩ := h
          exact P4.cover_spans _ (mem_biUnion.mpr
            ⟨u,List.mem_toFinset.mpr (List.mem_cons_of_mem _ hu),hu'⟩) (he ▸ ht)
        · exact h
      · exact Or.inr hpaid
    · rw [List.mem_singleton.mp h]
      exact ih hb

theorem mark_bounds {xs : List (Item d)} (hi : SC.Phi.Inv g xs) (hy : y ∈ xs) :
    y.lo ≤ D4.mark y ∧ D4.mark y ≤ y.hi := by
  cases y with
  | ob => exact ⟨le_rfl,hi.lohi _ hy⟩
  | wd v =>
    obtain ⟨hl,hr⟩ := P6.pivot_bounds v (hi.pos v (mem_words hy)).2 (hi.lohi _ hy)
    refine ⟨?_,hr⟩
    cases he : v.st.cdPiv <;> simp [D4.mark,Item.lo,he] at hl ⊢
    exact hl


/-- Every old mark remains either as a mark or a permanent site.
New marks may be introduced only inside old obstacles. -/
structure Trace (P : Finset ℕ) (xs ys : List (Item d)) : Prop where
  keeps : ∀ y ∈ xs, D4.mark y ∈ P ∨ ∃ z ∈ ys, D4.mark z = D4.mark y
  inside : ∀ z ∈ ys, ∃ y ∈ xs, D4.mark z = D4.mark y ∨ Holds y (D4.mark z)

variable {P : Finset ℕ} {xs ys us vs : List (Item d)}

theorem Trace.refl (P : Finset ℕ) (ys : List (Item d)) : Trace P ys ys :=
  ⟨fun y hy => .inr ⟨y,hy,rfl⟩,fun y hy => ⟨y,hy,.inl rfl⟩⟩

theorem Trace.append (hu : Trace P xs ys) (hv : Trace P us vs) :
    Trace P (xs ++ us) (ys ++ vs) := by
  constructor
  · intro y hy
    rcases List.mem_append.mp hy with h|h
    · rcases hu.keeps _ h with h|⟨z,hz,he⟩
      · exact .inl h
      · exact .inr ⟨z,List.mem_append_left _ hz,he⟩
    · rcases hv.keeps _ h with h|⟨z,hz,he⟩
      · exact .inl h
      · exact .inr ⟨z,List.mem_append_right _ hz,he⟩
  · intro z hz
    rcases List.mem_append.mp hz with h|h
    · obtain ⟨y,hy,he⟩ := hu.inside _ h
      exact ⟨y,List.mem_append_left _ hy,he⟩
    · obtain ⟨y,hy,he⟩ := hv.inside _ h
      exact ⟨y,List.mem_append_right _ hy,he⟩

private theorem wall_trace {R lo hi : ℕ} {att : List (SC.Phi.Rec d)}
    (hg : 1 ≤ g) (ha : SC.Phi.Inv g a.work) (hc : P4.Account R a)
    (hy : .ob lo hi att ∈ a.work) (ht : hi ≤ t)
    (hleft : lo ∈ P ∨ P4.Has a.walls lo) (stop : Bool) :
    Trace P [.ob lo hi att] ((wallSpans g a lo hi stop).map (sliceItem att)) := by
  have ho : lo ≤ hi := ha.lohi _ hy
  let Y := (a.walls.filter (enclosed (lo,hi))).toFinset.biUnion fun z => Icc z.1 z.2
  let S := if stop then insert lo Y else Y
  have hb : ∀ k ∈ S, k ≤ hi := by
    intro k hk
    have hb (h : k ∈ Y) : k ≤ hi := by
      obtain ⟨z,hz,hm⟩ := mem_biUnion.mp h
      have he := (List.mem_filter.mp (List.mem_toFinset.mp hz)).2
      exact (mem_Icc.mp hm).2.trans (of_decide_eq_true he).2
    unfold S at hk
    split at hk
    · rcases mem_insert.mp hk with rfl|h
      · exact ho
      exact hb h
    · exact hb hk
  constructor
  · intro y h
    rw [List.mem_singleton.mp h]
    rcases hleft with h|⟨z,hz,hzi⟩
    · exact .inl h
    right
    have he := P4.contains_of_cover hg (P4.sep_work ha) (List.mem_map_of_mem hy)
      (mem_Icc.mpr ⟨le_rfl,ho⟩ : lo ∈ P4.region (P4.loc (.ob lo hi att))) hzi
      (fun j hj => by
        obtain ⟨v,hv,h⟩ := P4.Account.inside hc _ ⟨z,hz,hj⟩
        exact P4.has_loc.mpr ⟨v,hv,(P4.at_ob.mp h).2⟩)
    have hm : lo ∈ Y := mem_biUnion.mpr ⟨z,List.mem_toFinset.mpr
      (List.mem_filter.mpr ⟨hz,decide_eq_true he⟩),hzi⟩
    have hm' : lo ∈ S := by unfold S; split <;> simp [hm]
    obtain ⟨u,hu,hu'⟩ := P4.cover_spans g hm' (ho.trans ht)
    change u ∈ wallSpans g a lo hi stop at hu
    exact ⟨_,List.mem_map.mpr ⟨u,hu,rfl⟩,
      le_antisymm (mem_Icc.mp hu').1 (P5.wall_bounds hu).1⟩
  · intro y h
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
    have hi' : z.1 ∈ S := ((mem_spans.mp hz).ends (fun k hk => (hb k hk).trans ht)).1
    exact ⟨_,List.mem_singleton_self _,Or.inr ⟨(P5.wall_bounds hz).1,hb _ hi'⟩⟩

private theorem grouped_trace {R : ℕ} (hg : 1 ≤ g) (ha : SC.Phi.Inv g a.work)
    (hc : P4.Account R a) (ht : ∀ y ∈ a.work, y.hi ≤ t)
    (hleft : ∀ y ∈ a.work, isOb y = true → y.lo ∈ P ∨ P4.Has a.walls y.lo)
    {ws : List (WWord d)} {bs : List (Block d)} (hs : xs ⊆ a.work)
    (hb : bs ∈ D4.group g a xs ws) :
    Trace P (ws.map Item.wd ++ xs) (bs.flatMap Block.work) := by
  induction xs generalizing ws bs with
  | nil =>
    cases ws <;> simp [D4.group] at hb
    subst bs
    exact Trace.refl _ _
  | cons y xs ih =>
    have hy := hs List.mem_cons_self
    have hs' : xs ⊆ a.work := fun _ hz => hs (List.mem_cons_of_mem _ hz)
    cases y with
    | ob lo hi att =>
      rw [D4.group] at hb
      obtain ⟨bs',hb',rfl⟩ := List.mem_map.mp hb
      have he := wall_trace hg ha hc hy (ht _ hy) (hleft _ hy rfl) (!ws.isEmpty)
      have h := (Trace.refl P (ws.map Item.wd)).append he
      rw [List.flatMap_append,P4.slice_flat g a lo hi att ws ((ha.lohi _ hy).trans (ht _ hy))]
      simpa using h.append (ih hs' hb')
    | wd v =>
      rw [D4.group] at hb
      split at hb
      · contradiction
      have close_case (h : bs ∈ (D4.group g a xs []).map (⟨ws,.wd v⟩ :: ·)) :
          Trace P (ws.map Item.wd ++ Item.wd v :: xs) (bs.flatMap Block.work) := by
        obtain ⟨bs',hb',rfl⟩ := List.mem_map.mp h
        have hxs : Trace P xs (bs'.flatMap Block.work) := ih hs' hb'
        have h' := (Trace.refl P (ws.map Item.wd ++ [.wd v])).append hxs
        rw [List.append_assoc,List.singleton_append,List.append_assoc,List.singleton_append] at h'
        rw [List.flatMap_cons,Block.work,List.append_assoc,List.singleton_append]
        exact h'
      split at hb
      · rcases List.mem_append.mp hb with hh|hh
        · exact close_case hh
        simpa using ih hs' hh
      exact close_case hb

def declared (P : Finset ℕ) (ys : List (Item d)) :=
  P ∪ (ys.map D4.mark).toFinset

theorem Trace.hit (h : Trace P xs ys) (hp : ∀ k ∈ P, ∃ y ∈ xs, Holds y k)
    (hi : i ∈ declared P ys) :
    ∃ y ∈ xs, i = D4.mark y ∨ Holds y i := by
  rcases mem_union.mp hi with h₁|h₁
  · obtain ⟨y,hy,h⟩ := hp i h₁
    exact ⟨y,hy,Or.inr h⟩
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp h₁)
  exact h.inside y hy

structure Next (M : Finset ℕ) (t i j : ℕ) : Prop where
  lt : i < j
  le : j ≤ t
  mem : j ∈ M
  empty : Disjoint (Icc (i+1) (j-1)) M

theorem Next.eval {M : Finset ℕ} {j : ℕ} (h : Next M t i j) (f : ℕ → ℂ) (z : ℂ) :
    SC.KID.kAtFirstMark i (t-i) M f z = f (j-i) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := h
  have he : i + (j-i) = j := by omega
  have hk := SCPlace.N.b22_stretch_invar_proof i (t-i) (j-i)
    (Icc (i+1) (j-1)) M ∅ f z (by omega) (by omega) (by rwa [he])
    (by rw [he]) (by rwa [he]) (by simp)
  rw [union_empty] at hk
  exact hk.2

theorem first_next (hi : SC.Phi.Inv g a.work) (ht : ∀ y ∈ a.work, y.hi ≤ t)
    (he : EndsWall a.work) (hp : ∀ k ∈ P, ∃ y ∈ a.work, Holds y k)
    (h : Trace P a.work ys) {v : WWord d} (hv : Item.wd v ∈ a.work) :
    Next (declared P ys) t (vm v) (following a v) := by
  obtain ⟨pre,post,hw⟩ := List.append_of_mem hv
  cases post with
  | nil => exact False.elim (he v (by simp [hw]))
  | cons z zs =>
    have hz : z ∈ a.work := by rw [hw]; simp
    have hf : following a v = D4.mark z := linked a hi pre v _ hw
    rw [hf]
    obtain ⟨hl,hr⟩ := mark_bounds hi hv
    obtain ⟨hl',hr'⟩ := mark_bounds hi hz
    have hs := all_gaps hi.gap hi.lohi
    rw [hw] at hs
    obtain ⟨_,hs,hpre⟩ := List.pairwise_append.mp hs
    obtain ⟨hgap,hpost⟩ := List.pairwise_cons.mp hs
    have hlt := hgap z List.mem_cons_self
    unfold vm
    refine ⟨by omega,hr'.trans (ht _ hz),?_,?_⟩
    · rcases h.keeps z hz with h₁|⟨z',hz',he⟩
      · exact mem_union_left _ h₁
      exact mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨z',hz',he⟩))
    · apply disjoint_left.mpr
      intro i h₁ h₂
      obtain ⟨h₃,h₄⟩ := mem_Icc.mp h₁
      obtain ⟨u,hu,he⟩ := h.hit hp h₂
      have hb : u.lo ≤ i ∧ i ≤ u.hi := by
        rcases he with he|he
        · rw [he]; exact mark_bounds hi hu
        exact mem_Icc.mp (P4.at_ob.mp he).2
      rw [hw,List.mem_append,List.mem_cons,List.mem_cons] at hu
      rcases hu with h'|hv'|hz'|h'
      · have := hpre _ h' _ List.mem_cons_self
        omega
      · subst u
        exact he.elim (fun e => by omega) (fun h => h)
      · subst u
        rcases he with e|e
        · omega
        cases z <;> simp [Holds,D4.mark,Item.lo] at hb h₄ hr' hl' e
        omega
      · have := (List.pairwise_cons.mp hpost).1 u h'
        omega

theorem bounds_layer {n : ℕ} {b : Replay d x.t} (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (ha : b ∈ layer L p x w n) : ∀ y ∈ b.work, y.hi ≤ x.t := by
  have hi := (layer_valid p x L w hr hg ha).1
  have hp := all_gaps hi.gap hi.lohi
  obtain ⟨z,hz,_,he⟩ := (layer_protected p x L w hr hg ha).last
  obtain ⟨l,hl⟩ := List.getLast?_eq_some_iff.mp hz
  have hzo := hi.lohi z (by rw [hl]; simp)
  intro y hy
  rw [hl] at hy hp
  rcases List.mem_append.mp hy with hy|hy
  · have := (List.pairwise_append.mp hp).2.2 y hy z List.mem_cons_self
    omega
  · rw [List.mem_singleton.mp hy,he]

theorem next_group (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {b : Replay d x.t} (ha : b ∈ finals L p x (permanents x.P w))
    {bs : List (Block d)} (hb : bs ∈ D4.group L.block.g b b.work [])
    {v : WWord d} (hv : Item.wd v ∈ b.work) :
    Next (declared (permanents x.P w) (bs.flatMap Block.work)) x.t (vm v) (following b v) := by
  change b ∈ layer L p x w (rounds L p x (permanents x.P w)) at ha
  have hp := layer_protected p x L w hr hg ha
  have ht := bounds_layer hr hg ha
  have hi := (layer_valid p x L w hr hg ha).1
  have hc := P4.accounts hd p x L w hr hg ha
  have h := grouped_trace (by omega : 1 ≤ L.block.g) hi hc ht
    (fun y hy ho => left_paid hd hr hg ha y hy ho ((hi.lohi _ hy).trans (ht _ hy)))
    (List.Subset.refl _) hb
  apply first_next hi ht _ (fun _ hk => hp.holds _
    (mem_insert_of_mem (mem_insert_of_mem hk))) h hv
  intro v he
  obtain ⟨z,hz,h',_⟩ := hp.last
  cases Option.some.inj (hz.symm.trans he)
  exact h'

open private product_hist from CritFPTAS.CA1V2_P7_Stretches

/-- Restriction retains the list of issuer marks, even when wires
are installed after all the frames have been chosen. -/
private theorem mark_projection {b : Replay d x.t} {bs : List (Block d)}
    {c : List (Part d x.t)} (hc : c ∈ fromBlocks L p x w b bs) :
    c.map (fun u => u.recd.base.marks) =
      bs.map (fun B => insert (D4.mark B.terminal)
        (B.stretch.map (fun v => v.st.cdPiv.getD 0)).toFinset) := by
  let κ := fun a : Replay d x.t => insert (D4.mark (D4.terminal a))
    ((D4.stretch a).map (fun v => v.st.cdPiv.getD 0)).toFinset
  let φ := fun F : Frame d x.t => F.recd.base.marks
  let H := bs.map (restrictTo L.block.g p.R b)
  obtain ⟨hc,_⟩ := (placed_iff L p x w H c).mp hc
  obtain ⟨fs,hfs,hw⟩ := List.mem_flatMap.mp hc
  obtain ⟨us,hu,he⟩ := List.mem_filterMap.mp hw
  have h₁ := product_hist H (frames L p x w) κ φ (by
    intro a F h
    obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    rfl) hfs
  have h₂ := product_hist fs (wire x w (fs.flatMap fun F => declarations L x w F.hist F.recd)
    (fs.flatMap fun F => D4.rows F.recd)) φ φ (by
      intro a F h
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
      rfl) hu
  dsimp only at he
  split at he
  · cases he
    rw [List.map_map]
    refine (h₂.trans h₁).trans ?_
    simp only [H,List.map_map,Function.comp_def,κ,P4.terminal_eq,P4.stretch_eq]
  · contradiction

def allMarks (P : Finset ℕ) (c : List (Part d t)) : Finset ℕ :=
  P ∪ (c.map fun u => u.recd.base.marks).foldr (· ∪ ·) ∅

theorem allMarks_eq (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {b : Replay d x.t} (ha : b ∈ finals L p x (permanents x.P w))
    {bs : List (Block d)} (hb : bs ∈ D4.group L.block.g b b.work [])
    {c : List (Part d x.t)} (hc : c ∈ fromBlocks L p x w b bs) :
    allMarks (permanents x.P w) c =
      declared (permanents x.P w) (bs.flatMap Block.work) := by
  have hm := mark_projection hc
  change b ∈ layer L p x w (rounds L p x (permanents x.P w)) at ha
  have hi := (layer_valid p x L w hr hg ha).1
  have hacc := P4.accounts hd p x L w hr hg ha
  have hcl := (P4.grouped_slices (by omega : 1 ≤ L.block.g) hi
    (bounds_layer hr hg ha) hacc (ws := []) (xs := b.work)
    (by simp) (by simp) (all_gaps hi.gap hi.lohi) hb).2
  rw [allMarks,declared,hm]
  clear hm hc hb
  congr 1
  induction bs with
  | nil => simp
  | cons B bs ih =>
    have he : B.stretch.map (fun v => v.st.cdPiv.getD 0) =
        (B.stretch.map Item.wd).map D4.mark := by
      rw [List.map_map]
      refine List.map_congr_left fun v hv => ?_
      obtain ⟨j,hj⟩ := (hcl B List.mem_cons_self).1 v hv
      simp [D4.mark,hj,WSt.cdPiv]
    have hh := ih (fun y hy => hcl y (List.mem_cons_of_mem _ hy))
    simp only [List.map_cons,List.foldr_cons,hh,he,List.flatMap_cons,Block.work,List.map_append,
      List.toFinset_append,List.map_nil,List.toFinset_cons,List.toFinset_nil]
    ext k
    simp [or_comm]

open ConcreteD SCLevels D8

/-- Evaluate the signed B22 menu in an actual grouping at the
unsplit work list's successor. -/
theorem recombine_group (hd : 2 ≤ d) (hR : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {b : Replay d x.t} (ha : b ∈ finals L p x (permanents x.P w))
    {bs : List (Block d)} (hb : bs ∈ D4.group L.block.g b b.work [])
    {c : List (Part d x.t)} (hc : c ∈ fromBlocks L p x w b bs)
    {u : WWord d} (hu : Item.wd u ∈ b.work)
    (η : Ω L p x) (I : IRec2 d) (idx : D6.Index d x.t)
    (s : Fin d) (wd : ℕ) (r : RowD) (hp : r.pos = vm u)
    (ht : r.term = .static) (hr : r.alt = none) (hs : D4.short r = true)
    (hi : D6.physical x w idx = some (r.pos,s)) (hj : idx.isRight = true)
    (D : Labels x) (v : ℂ) :
    let K := gapProbe L p x w η I idx wd r D v
    (((D4.alternatives x.t true r).flatMap (D4.terms L x w s true 0)).map
      fun q => if Disjoint (allMarks (permanents x.P w) c) q.forbWin then
        lawRow L p x w η I idx (D4.annotate wd none q) D v else 0).sum =
      if successor x w r then K (some (following b u - vm u)) else K none := by
  dsimp only
  rw [allMarks_eq hd hR hg ha hb hc,
      recombine_alternatives L p x w η I idx hd s wd r ht hr hs hi hj]
  rw [hp,(next_group hd hR hg ha hb hu).eval]

/-- The two forbidden-window clauses operate on the same set of
marks. This includes the issuing record and its own stretch. -/
theorem window_clauses (c : List (Part d t)) :
    ((∀ u ∈ c, Disjoint u.recd.base.forb (wallMk P)) ∧
      (∀ i ∈ (univ : Finset (Fin c.length)), ∀ j ∈ univ,
        Disjoint (placed c j).base.marks (placed c i).base.forb)) ↔
    ∀ u ∈ c, ∀ r ∈ u.recd.base.rows, Disjoint (allMarks P c) r.forbWin := by
  have hM (F : Finset ℕ) : Disjoint (allMarks P c) F ↔
      Disjoint F (wallMk P) ∧ ∀ u ∈ c, Disjoint u.recd.base.marks F := by
    rw [allMarks,disjoint_union_left]
    apply and_congr disjoint_comm
    induction c with
    | nil => simp
    | cons u c ih => simp [disjoint_union_left,ih]
  have hf (I : IRec d) : (∀ r ∈ I.rows, Disjoint (allMarks P c) r.forbWin) ↔
      Disjoint (allMarks P c) I.forb := by
    unfold IRec.forb
    induction I.rows with
    | nil => simp
    | cons r l ih => simp [disjoint_union_right,ih]
  simp_rw [hf,hM]
  simp only [mem_univ,forall_const,List.forall_mem_iff_get,placed,forall_and]

theorem valid_window {c : List (Part d x.t)} (hv : D4.valid L x w c) :
    ∀ u ∈ c, ∀ r ∈ u.recd.base.rows, Disjoint (allMarks (permanents x.P w) c) r.forbWin :=
  (window_clauses c).mp ⟨fun u hu => (hv.1 u hu).2.1,hv.2.2.2.1⟩
end CritFPTAS.CA1V2J.P7.Stretch
