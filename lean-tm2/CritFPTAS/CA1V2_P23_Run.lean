import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D9
import CritFPTAS.CA1V2_P3

/-! # P23. The sentinel-only run behind a single free block

Specialize P3's reachability and P4's occupied-site accounting to the
empty permanent set. The statements for full histories use
the permanent set of a walk. Here an occupied wall must force a wall
block even when the walk never supplied any other permanent site. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P23
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N SC.Phi.N.lemmaB_inj_aux
open D2 P3 P3.Barrier
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
variable {d t g R i : ℕ} {s : Source d t} {z u : Span} {xs : List Span}

private abbrev region (z : Span) := Icc z.1 z.2
private abbrev loc (y : Item d) : Span := (y.lo,y.hi)

private def Apart (g : ℕ) (a b : Span) : Prop := a.2 + g < b.1
private def Has (xs : List Span) (i : ℕ) : Prop := ∃ z ∈ xs, i ∈ region z

private theorem compare_spans (h : xs.Pairwise (Apart g)) (hz : z ∈ xs) (hu : u ∈ xs) :
    z = u ∨ z.2 + g < u.1 ∨ u.2 + g < z.1 := by
  obtain ⟨a,rfl⟩ := List.mem_iff_get.mp hz
  obtain ⟨b,rfl⟩ := List.mem_iff_get.mp hu
  rcases lt_trichotomy a b with h'|rfl|h'
  · exact .inr (.inl (h.rel_get_of_lt h'))
  · exact .inl rfl
  · exact .inr (.inr (h.rel_get_of_lt h'))

private theorem contains_of_cover (hg : 1 ≤ g) (h : xs.Pairwise (Apart g)) (hz : z ∈ xs)
    (hi : i ∈ region z) (hi' : i ∈ region u) (hc : ∀ j ∈ region u, Has xs j) :
    z.1 ≤ u.1 ∧ u.2 ≤ z.2 := by
  rw [mem_Icc] at hi hi'
  have near (j : ℕ) (hj : j ∈ region u) (hl : z.1 ≤ j + 1) (hr : j ≤ z.2 + 1) :
      z.1 ≤ j ∧ j ≤ z.2 := by
    obtain ⟨a,ha,ha'⟩ := hc j hj
    rw [mem_Icc] at ha'
    rcases compare_spans h hz ha with rfl|e|e <;> omega
  constructor
  · by_contra hn
    have := near (z.1-1) (mem_Icc.mpr ⟨by omega,by omega⟩) (by omega) (by omega)
    omega
  · by_contra hn
    have := near (z.2+1) (mem_Icc.mpr ⟨by omega,by omega⟩) (by omega) le_rfl
    omega

private def Ob (ws : List (Item d)) (i : ℕ) := ∃ y ∈ ws, Holds y i

private theorem at_ob {y : Item d} : Holds y i ↔ isOb y = true ∧ i ∈ region (loc y) := by
  cases y <;> simp [Holds,isOb,region,Item.lo,Item.hi]

private theorem has_loc {ws : List (Item d)} :
    Has (ws.map loc) i ↔ ∃ y ∈ ws, i ∈ region (loc y) := by
  simp [Has]

private theorem sep_work {ws : List (Item d)} (hi : SC.Phi.Inv g ws) :
    (ws.map loc).Pairwise (Apart g) :=
  List.pairwise_map.mpr (all_gaps hi.gap hi.lohi)

private theorem cover_spans {U : Finset ℕ} (g : ℕ) (hi : i ∈ U) (ht : i ≤ t) : Has (spans g t U) i :=
  exists_interval (mem_filter.mpr ⟨mem_range.mpr (by omega),i,hi,i,hi,le_rfl,le_rfl,by omega⟩)

private theorem bridge {ws : List (Item d)} (hi : SC.Phi.Inv g ws)
    {j k : ℕ} (hj : Ob ws j) (hk : Ob ws k) (h₁ : j ≤ i) (h₂ : i ≤ k) (h₃ : k ≤ j+g) :
    Ob ws i := by
  obtain ⟨y,hy,hy'⟩ := hj
  obtain ⟨z,hz,hz'⟩ := hk
  obtain ⟨ho,ha⟩ := at_ob.mp hy'
  have hb := (at_ob.mp hz').2
  rw [mem_Icc] at ha hb
  refine ⟨y,hy,at_ob.mpr ⟨ho,mem_Icc.mpr ⟨ha.1.trans h₁,?_⟩⟩⟩
  rcases compare_spans (sep_work hi) (List.mem_map_of_mem hy) (List.mem_map_of_mem hz) with h|h|h
  · rw [h]; exact h₂.trans hb.2
  · omega
  · omega

private theorem ob_close {ws : List (Item d)} {U : Finset ℕ} (hi : SC.Phi.Inv g ws)
    (hu : ∀ j ∈ U, Ob ws j) (hx : Has (spans g t U) i) : Ob ws i := by
  obtain ⟨z,hz,h⟩ := hx
  obtain ⟨_,a,ha,b,hb,h₁,h₂,h₃⟩ := mem_filter.mp ((mem_spans.mp hz).fill h)
  exact bridge hi (hu a ha) (hu b hb) h₁ h₂ h₃

private structure Account (R : ℕ) (a : Replay d t) : Prop where
  cover : ∀ i ∈ support R a.src, Has (a.work.map loc) i
  paid : ∀ i ∈ support R a.src, Ob a.work i → Has a.walls i
  inside : ∀ i, Has a.walls i → Ob a.work i

private theorem start_account {P : Finset ℕ} (hs : s ∈ sources d t)
    (hp : ∀ i ∈ P, i ≤ t) (hg : 1 ≤ g) (hi : SC.Phi.Inv g (beginReplay g R P s).work) :
    Account R (beginReplay g R P s) := by
  let U := support R s
  let S := insert 0 (insert t P)
  let B := insert 0 (insert t U)
  let F := fixedSpans g t S U
  let ws := (spans g t (U ∪ S)).map (item R s S)
  have hb : ∀ i ∈ B, i ≤ t := by
    simp only [B,mem_insert]
    rintro i (rfl|rfl|h)
    · exact Nat.zero_le _
    · exact le_rfl
    · exact support_bound hs i h
  have ht : ∀ i ∈ S, i ≤ t := by
    simp only [S,mem_insert]
    rintro i (rfl|rfl|h)
    · exact Nat.zero_le _
    · exact le_rfl
    · exact hp i h
  have h0 : 0 ∈ S := mem_insert_self ..
  have hT : t ∈ S := mem_insert_of_mem (mem_insert_self ..)
  have hBS : U ∪ S = B ∪ S := by ext; simp [S,B]
  have barriers := start_protected R g s ht hT hs
  change SC.Phi.Inv g ws at hi
  constructor
  · intro i hu
    obtain ⟨z,hz,hz'⟩ := cover_spans g (mem_union_left S hu) (support_bound hs i hu)
    apply has_loc.mpr
    refine ⟨_,List.mem_map.mpr ⟨z,hz,rfl⟩,?_⟩
    unfold item
    split <;> exact hz'
  · intro i hu ho
    change i ∈ U at hu
    change Ob ws i at ho
    obtain ⟨a,ha,hmi⟩ := cover_spans g
      (show i ∈ B from mem_insert_of_mem (mem_insert_of_mem hu)) (hb i (by simp [B,hu]))
    have hw : (witOf g S a).isSome := by
      by_contra hn
      obtain ⟨y,hy,hyi⟩ := ho
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
      change z ∈ spans g t (U ∪ S) at hz
      rw [hBS] at hz
      have hfree := (free_iff hg hb ht).mpr ⟨ha,hn⟩
      unfold item at hyi
      split at hyi
      · contradiction
      · rename_i hn'
        have eq := (mem_spans.mp hfree.1).unique (mem_spans.mp hz) hmi (mem_Icc.mpr hyi)
        exact hn' (eq ▸ hfree.2)
    have haf : a ∈ F := List.mem_filter.mpr ⟨ha,hw⟩
    have hn : ¬ Disjoint U (region a) := fun h => disjoint_left.mp h hu hmi
    change Has (paidWalls g t S U F) i
    unfold paidWalls
    apply cover_spans _ _ (support_bound hs i hu)
    refine mem_biUnion.mpr ⟨a,List.mem_toFinset.mpr haf,?_⟩
    obtain ⟨o,he⟩ := Option.isSome_iff_exists.mp hw
    rw [if_neg hn,he]
    rw [mem_Icc] at hmi
    exact mem_Icc.mpr ⟨min_le_of_left_le hmi.1,le_max_of_le_left hmi.2⟩
  · intro i hx
    change Has (paidWalls g t S U F) i at hx
    refine ob_close hi ?_ hx
    intro j hj
    obtain ⟨z,hz,hj⟩ := mem_biUnion.mp hj
    have hz' : z ∈ F := List.mem_toFinset.mp hz
    have hh := Coordinates.fixed_covered hg ht h0 hT hs hz'
    have hord := (mem_spans.mp (List.mem_filter.mp hz').1).ord
    split at hj
    · contradiction
    split at hj
    · rename_i o he
      have hop : o ∈ S ∧ InEnl g z o := by
        unfold witOf at he
        split at he
        · rename_i h
          obtain rfl := Option.some.inj he
          exact mem_filter.mp (min'_mem _ h)
        · contradiction
      have hob := barriers.holds o hop.1
      obtain ⟨h₁,h₂⟩ := hop.2
      rw [mem_Icc] at hj
      by_cases h : j < z.1
      · exact bridge hi hob (hh _ (mem_Icc.mpr ⟨le_rfl,hord⟩)) (by omega) h.le h₁
      by_cases h' : z.2 < j
      · exact bridge hi (hh _ (mem_Icc.mpr ⟨hord,le_rfl⟩)) hob h'.le (by omega) h₂
      exact hh _ (mem_Icc.mpr ⟨by omega,by omega⟩)
    · contradiction

/-! The removed window is a consecutive sublist. Both ends of this
window lie in the new item, and the two remaining lists exclude its
whole span. -/

open D3
variable {a : Replay d t} {r : Move d}

private def front (r : Move d) :=
  r.pre ++ if jLE r.events then [] else [r.left]

private def back (r : Move d) :=
  (if jRE r.events then [] else [r.right]) ++ r.post

private def eaten (r : Move d) :=
  (if jLE r.events then [r.left] else []) ++ [.wd r.word] ++
    (if jRE r.events then [r.right] else [])

private theorem new_list (r : Move d) : r.work = front r ++ r.result :: back r := by
  simp [Move.work,front,back,wrap,List.append_assoc]

private theorem window {ws : List (Item d)} (hw : ws = r.pre ++ r.left :: .wd r.word ::
    r.right :: r.post) : ws = front r ++ eaten r ++ back r := by
  rw [hw]; unfold front eaten back; split_ifs <;> simp

private theorem stays {y : Item d} (h : y ∈ front r ∨ y ∈ back r)
    (hn : SC.Phi.Inv g r.work) : y.hi + g < r.result.lo ∨ r.result.hi + g < y.lo := by
  have hp := all_gaps hn.gap hn.lohi
  rw [new_list] at hp
  obtain ⟨_,h₁,h₂⟩ := List.pairwise_append.mp hp
  exact h.imp (fun h => h₂ _ h _ List.mem_cons_self) (fun h => (List.pairwise_cons.mp h₁).1 _ h)

set_option maxHeartbeats 1400000 in
private theorem step_account (hd : 2 ≤ d) (hg : 2 ≤ g)
    (hs : a.src ∈ sources d t) (ha : Account R a)
    (hi : SC.Phi.Inv g a.work) (hn : SC.Phi.Inv g r.work) (hr : r ∈ moves g a.work)
    (P : Finset ℕ) (j : ℕ) : Account R (advance g P a r j) := by
  let l : Layer d := ⟨a.work, fun _ _ => 0, []⟩
  have hv : Coordinates.Valid {a.src with centered := ∅} l :=
    ⟨fun _ _ _ _ _ _ => rfl,by simp,by simp [l]⟩
  obtain ⟨hf,_,hy⟩ := Coordinates.move_focus (l := l) hr
  change focus a.work = _ at hf
  have hw : a.work = front r ++ eaten r ++ back r := window (focus_spec hf).1
  obtain ⟨hlo,hhi,hleft,hright⟩ := (Coordinates.result_move hd hg hi hv hr).1
  have hh := hi.gap
  rw [(focus_spec hf).1] at hh
  obtain ⟨hb,hc⟩ := gap_win hh
  have hv' : r.word.s ≤ r.word.e := hi.lohi (.wd r.word) (by rw [hw]; simp [eaten])
  have within : ∀ y ∈ eaten r, r.result.lo ≤ y.lo ∧ y.hi ≤ r.result.hi := by
    intro y h
    simp only [eaten,List.mem_append,List.mem_singleton] at h
    rcases h with (h|rfl)|h
    · split at h
      · rename_i hl
        rw [List.mem_singleton.mp h,hleft hl]
        exact ⟨le_rfl,by omega⟩
      · contradiction
    · exact ⟨hlo,hhi⟩
    · split at h
      · rename_i hr'
        rw [List.mem_singleton.mp h,hright hr']
        exact ⟨by omega,le_rfl⟩
      · contradiction
  have mid : ∀ i ∈ support R a.src, i ∈ region (loc r.result) ↔ Has ((eaten r).map loc) i := by
    intro i hi'
    rw [has_loc]
    constructor
    · intro h
      obtain ⟨y,hy,hj⟩ := has_loc.mp (ha.cover _ hi')
      refine ⟨y,?_,hj⟩
      rw [hw] at hy
      simp only [List.mem_append] at hy
      by_contra he
      have hstay := stays (r := r) (y := y) (by tauto) hn
      simp only [region,mem_Icc] at hj h
      omega
    · rintro ⟨y,hy,h⟩
      obtain ⟨hl,hu⟩ := within y hy
      exact mem_Icc.mpr ⟨hl.trans (mem_Icc.mp h).1,(mem_Icc.mp h).2.trans hu⟩
  have keep : ∀ y, y ∈ front r ∨ y ∈ back r → y ∈ a.work := by
    intro y h; rw [hw]; simp only [List.mem_append]; tauto
  have old_paid (i : ℕ) (hi : i ≤ t) (hw : Has a.walls i) : Has (r.walls g t a.walls) i := by
    unfold Move.walls
    split
    · obtain ⟨z,hz,h⟩ := hw
      exact cover_spans g (mem_biUnion.mpr ⟨z,List.mem_toFinset.mpr (List.mem_cons_of_mem _ hz),h⟩) hi
    · exact hw
  constructor
  · intro i h
    obtain ⟨y,hy,hj⟩ := has_loc.mp (ha.cover _ h)
    rw [hw] at hy
    change Has (r.work.map loc) i
    rw [new_list,has_loc]
    simp only [List.mem_append] at hy
    rcases hy with (h₁|h₁)|h₁
    · exact ⟨y,by simp [h₁],hj⟩
    · exact ⟨_,by simp, (mid _ h).mpr (has_loc.mpr ⟨y,h₁,hj⟩)⟩
    · exact ⟨y,by simp [h₁],hj⟩
  · intro i h ho
    have ht := support_bound hs i h
    by_cases hold : Ob a.work i
    · exact old_paid _ ht (ha.paid _ h hold)
    change Ob r.work i at ho
    obtain ⟨y,hy',hy''⟩ := ho
    rw [new_list,List.mem_append,List.mem_cons] at hy'
    have he : y = r.result := by
      by_contra he; exact hold ⟨y,keep _ (by tauto),hy''⟩
    subst y
    obtain ⟨hob,hy'⟩ := at_ob.mp hy''
    change Has (r.walls g t a.walls) i
    rw [Move.walls,if_pos hob]
    apply cover_spans _ _ ht
    refine mem_biUnion.mpr ⟨r.hull,List.mem_toFinset.mpr List.mem_cons_self,?_⟩
    have hl : r.left ∈ a.work := by rw [(focus_spec hf).1]; simp
    have hr' : r.right ∈ a.work := by rw [(focus_spec hf).1]; simp
    simp only [region,mem_Icc] at hy'
    rw [mem_Icc]
    constructor
    · simp only [Move.hull,Bool.and_eq_true]; split
      · rename_i hj
        have he := hleft hj.1
        by_contra hn
        exact hold ⟨_,hl,at_ob.mpr ⟨hj.2,mem_Icc.mpr ⟨by change r.left.lo ≤ i; omega,
          (le_of_not_ge hn)⟩⟩⟩
      · exact hy'.1
    · simp only [Move.hull,Bool.and_eq_true]; split
      · rename_i hj
        have he := hright hj.1
        by_contra hn'
        exact hold ⟨_,hr',at_ob.mpr ⟨hj.2,mem_Icc.mpr ⟨le_of_not_ge hn',
          by change i ≤ r.right.hi; omega⟩⟩⟩
      · exact hy'.2
  · intro i hw'
    have old (i) (hh : Has a.walls i) : Ob r.work i :=
      Coordinates.holds_move (l := l) hi hr i (ha.inside _ hh)
    change Has (r.walls g t a.walls) i at hw'
    unfold Move.walls at hw'
    split at hw'
    · rename_i hob
      refine ob_close hn ?_ hw'
      intro k hk
      obtain ⟨z,hz,hk⟩ := mem_biUnion.mp hk
      rcases List.mem_cons.mp (List.mem_toFinset.mp hz) with rfl|hz
      · cases he : r.result with
        | ob a b att => exact (Coordinates.hull_ok (l := l) hi hr hn he).2 k hk
        | wd => simp [he,isOb] at hob
      · exact old _ ⟨z,hz,hk⟩
    · exact old _ hw'


section
variable (L : Plan d) (p : Par) (x : Instc d) {n : ℕ} {a : Replay d x.t}

def sentinel (n : ℕ) : List (Replay d x.t) :=
  let P : Finset ℕ := ∅
  (fun l : List (Replay d x.t) => l.flatMap (reduce L x P))^[n]
    ((original x).map (start L p x P))

theorem sentinel_succ (n : ℕ) : sentinel L p x (n+1) =
    (sentinel L p x n).flatMap (reduce L x (∅ : Finset ℕ)) :=
  Function.iterate_succ_apply' _ _ _

theorem sentinel_reach (ha : a ∈ sentinel L p x n) :
    a.src ∈ original x ∧
    Reach L.block.g (start L p x (∅ : Finset ℕ) a.src).work a.work := by
  induction n generalizing a with
  | zero =>
    obtain ⟨s,h,rfl⟩ := List.mem_map.mp ha
    exact ⟨h, Reach.refl⟩
  | succ n ih =>
    rw [sentinel_succ] at ha
    obtain ⟨b,hb,hba⟩ := List.mem_flatMap.mp ha
    unfold reduce at hba
    split at hba
    · rename_i hun
      obtain ⟨⟨r,i⟩,hi,rfl⟩ := List.mem_map.mp hba
      have hm : r.work ∈ (moves L.block.g b.work).map Move.work :=
        List.mem_map.mpr ⟨r,List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hi),rfl⟩
      rw [exact_stages _ hun] at hm
      obtain ⟨v,hv,he⟩ := List.mem_filterMap.mp hm
      change v = some r.work at he
      subst v
      exact ⟨(ih hb).1,Reach.tail (ih hb).2 hv⟩
    · rw [List.mem_singleton] at hba
      subst a
      exact ih hb

theorem sentinel_valid (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (ha : a ∈ sentinel L p x n) :
    Inv L.block.g a.work ∧ none ∉ SC.Phi.step L.block.g a.work := by
  obtain ⟨hs,he⟩ := sentinel_reach L p x ha
  have hP : ∀ i ∈ insert 0 (insert x.t (∅ : Finset ℕ)), i ≤ x.t := by
    simp only [mem_insert]
    rintro i (rfl|rfl|hi)
    · exact Nat.zero_le _
    · exact le_rfl
    · exact (notMem_empty _ hi).elim
  have hc := initial_ok hs hr (le_trans (by decide : 1 ≤ 2) hg) hP
    (mem_insert_self ..) (mem_insert_of_mem (mem_insert_self ..))
  exact ⟨SC.Phi.N.lemmaI hc hg he, SC.Phi.N.lemmaX SC.Phi.N.lemmaI hc hg he⟩

theorem sentinel_protected (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (ha : a ∈ sentinel L p x n) :
    Protected (insert 0 (insert x.t (∅ : Finset ℕ))) x.t a.work := by
  induction n generalizing a with
  | zero =>
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
    apply start_protected p.R L.block.g s _ (mem_insert_of_mem (mem_insert_self ..)) hs
    simp only [mem_insert]
    rintro i (rfl | rfl | hi)
    · exact Nat.zero_le _
    · exact le_rfl
    · exact (notMem_empty _ hi).elim
  | succ n ih =>
    rw [sentinel_succ] at ha
    obtain ⟨a',ha',h⟩ := List.mem_flatMap.mp ha
    unfold reduce at h
    split at h
    · obtain ⟨⟨r,i⟩,hi,rfl⟩ := List.mem_map.mp h
      have hm : r ∈ moves L.block.g a'.work :=
        List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hi)
      unfold moves at hm
      cases hf : focus a'.work with
      | none => simp [hf] at hm
      | some win =>
        obtain ⟨pre,b,v,c,post⟩ := win
        rw [hf] at hm
        obtain ⟨es,_,hy0⟩ := List.mem_filterMap.mp hm
        obtain ⟨y,hy,rfl⟩ := Option.map_eq_some_iff.mp hy0
        have he := (focus_spec hf).1
        have hv := (sentinel_valid L p x hr hg ha').1
        have hgap := hv.gap
        rw [he] at hgap
        have h := gap_win hgap
        exact (ih ha').move he (nw_pres (b := b) (c := c) (v := v) (by omega) (by omega)
          (hv.lohi (.wd v) (by rw [he]; simp)) (hv.lohi b (by rw [he]; simp))
          (hv.lohi c (by rw [he]; simp)) hy)
    · rw [List.mem_singleton] at h
      exact h ▸ ih ha'

private theorem accounts (hd : 2 ≤ d) (p : Par) (x : Instc d) (L : Plan d)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) {a : Replay d x.t} {n : ℕ}
    (ha : a ∈ sentinel L p x n) : Account p.R a := by
  induction n generalizing a with
  | zero =>
    have hi := (sentinel_valid L p x hr hg ha).1
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
    exact start_account hs (by simp) (by omega) hi
  | succ n ih =>
    have hn := (sentinel_valid L p x hr hg ha).1
    rw [sentinel_succ] at ha
    obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp ha
    unfold reduce at h
    split at h
    · obtain ⟨⟨r,j⟩,hj,rfl⟩ := List.mem_map.mp h
      have hm : r ∈ moves L.block.g b.work := List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hj)
      exact step_account hd hg (sentinel_reach L p x hb).1 (ih hb)
        (sentinel_valid L p x hr hg hb).1 hn hm _ _
    · rw [List.mem_singleton.mp h]
      exact ih hb

theorem time_bound (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (ha : a ∈ sentinel L p x n) :
    ∀ y ∈ a.work, y.hi ≤ x.t := by
  have hi := (sentinel_valid L p x hr hg ha).1
  have hp := all_gaps hi.gap hi.lohi
  obtain ⟨z,hz,_,he⟩ := (sentinel_protected L p x hr hg ha).last
  obtain ⟨l,hl⟩ := List.getLast?_eq_some_iff.mp hz
  have hzo := hi.lohi z (by rw [hl]; simp)
  intro y hy
  rw [hl] at hy hp
  rcases List.mem_append.mp hy with hy|hy
  · have := (List.pairwise_append.mp hp).2.2 y hy z List.mem_cons_self
    omega
  · rw [List.mem_singleton.mp hy,he]

end

open D4 (Block group wallSpans wallBlocks)
private theorem grouping (hi : SC.Phi.Inv g a.work) (ht : ∀ y ∈ a.work, y.hi ≤ t)
    {ys : List (Item d)} (hsub : ys ⊆ a.work)
    {ws : List (WWord d)} (hw : ∀ v ∈ ws, v.st.cdPiv.isSome)
    {bs : List (Block d)} (hbs : bs ∈ group g a ys ws)
    (hf : ∀ b ∈ bs, ∃ v, b.terminal = .wd v) :
    ws ++ words ys = bs.flatMap (fun b => words b.work) ∧
    (∀ b ∈ bs, ∀ v ∈ b.stretch, v.st.cdPiv.isSome) ∧
    (∀ l h att, .ob l h att ∈ ys → ∀ z ∈ a.walls, l ≤ z.1 → z.2 ≤ h → z.1 ≤ z.2 → False) := by
  induction ys generalizing ws bs with
  | nil =>
    cases ws <;> simp [group] at hbs
    subst bs
    simp [words]
  | cons y ys ih =>
    have hs : ys ⊆ a.work := fun _ hz => hsub (List.mem_cons_of_mem _ hz)
    cases y with
    | ob l h att =>
      rw [group] at hbs
      obtain ⟨cs,hc,rfl⟩ := List.mem_map.mp hbs
      have hm : .ob l h att ∈ a.work := hsub List.mem_cons_self
      have hl : l ≤ h := hi.lohi _ hm
      have hh : h ≤ t := ht _ hm
      have he : wallSpans g a l h (!ws.isEmpty) = [] := by
        cases he : wallSpans g a l h (!ws.isEmpty) with
        | nil => rfl
        | cons z zs =>
          simp only [wallBlocks,he] at hf
          obtain ⟨v,hv⟩ := hf _ (List.mem_append_left _ List.mem_cons_self)
          simp [D4.sliceItem] at hv
      simp only [wallBlocks,he,List.nil_append] at hf ⊢
      have hem : ws = [] := by
        cases ws with
        | nil => rfl
        | cons v vs =>
          let S := (a.walls.filter (D4.enclosed (l,h))).toFinset.biUnion fun z => region z
          change spans g t (insert l S) = [] at he
          obtain ⟨z,hz,_⟩ := cover_spans g (mem_insert_self l S) (hl.trans hh)
          rw [he] at hz
          contradiction
      subst ws
      obtain ⟨hm',hc',ho⟩ := ih hs (by simp) hc hf
      refine ⟨hm',hc',?_⟩
      intro lo hi' as ho' z hz h₁ h₂ h₃
      rcases List.mem_cons.mp ho' with eq|hm
      · cases eq
        obtain ⟨u,hu,_⟩ := cover_spans g (mem_biUnion.mpr
          ⟨z,List.mem_toFinset.mpr (List.mem_filter.mpr
            ⟨hz,show D4.enclosed (l,h) z = true from decide_eq_true ⟨h₁,h₂⟩⟩),
            show z.1 ∈ region z from mem_Icc.mpr ⟨le_rfl,h₃⟩⟩) (h₃.trans (h₂.trans hh))
        unfold wallSpans at he
        simp only [List.isEmpty_nil,Bool.not_true,Bool.false_eq_true,if_false] at he
        rw [he] at hu
        contradiction
      · exact ho _ _ _ hm z hz h₁ h₂ h₃
    | wd v =>
      have close : bs ∈ (group g a ys []).map (⟨ws,.wd v⟩ :: ·) ∨
          (v.st.cdPiv.isSome ∧ bs ∈ group g a ys (ws ++ [v])) := by
        rw [group] at hbs
        split at hbs
        · contradiction
        split at hbs
        · exact (List.mem_append.mp hbs).imp_right fun h => ⟨by assumption,h⟩
        · exact .inl hbs
      rcases close with hc|⟨hcd,hc⟩
      · obtain ⟨cs,hcs,rfl⟩ := List.mem_map.mp hc
        obtain ⟨he,hc',ho⟩ := ih hs (ws := []) (by simp) hcs (fun _ hb => hf _ (List.mem_cons_of_mem _ hb))
        simp only [List.nil_append] at he
        refine ⟨?_,?_,?_⟩
        · rw [List.flatMap_cons,← he]
          simp [Block.work,words,List.filterMap_map]
        · intro b hb
          rcases List.mem_cons.mp hb with rfl | hb
          · exact hw
          · exact hc' _ hb
        · intro l h att hm
          exact ho _ _ _ (by simpa using hm)
      · obtain ⟨he,hc',ho⟩ := ih hs (ws := ws ++ [v]) (by
          intro u hu
          rcases List.mem_append.mp hu with hu|hu
          · exact hw _ hu
          · rwa [List.mem_singleton.mp hu]) hc hf
        refine ⟨by simpa [words] using he,hc',?_⟩
        intro l h att hm
        exact ho _ _ _ (by simpa using hm)

def Clean (a : Replay d t) : Prop := ∀ i ≤ t, ∀ z ∈ a.walls, i ∈ Icc z.1 z.2 → False

theorem single_free (hd : 2 ≤ d) (L : Plan d) (p : Par) (x : Instc d)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) {a : Replay d x.t}
    (ha : a ∈ finals L p x ∅) {b : Block d} (hb : [b] ∈ group L.block.g a a.work [])
    {v : WWord d} (hv : b.terminal = .wd v) :
    words a.work = b.stretch ++ [v] ∧ (∀ u ∈ b.stretch, u.st.cdPiv.isSome) ∧
      Clean a ∧ ∀ i ∈ support p.R a.src, ∃ u ∈ words a.work, i ∈ Icc u.s u.e := by
  change a ∈ sentinel L p x (rounds L p x ∅) at ha
  have hi := (sentinel_valid L p x hr hg ha).1
  have hacc := accounts hd p x L hr hg ha
  obtain ⟨he,hc,ho⟩ := grouping hi (time_bound L p x hr hg ha) (List.Subset.refl _)
    (by simp) hb (by simpa using (show ∃ u, b.terminal = .wd u from ⟨_,hv⟩))
  have hn : Clean a := by
    intro i _ z hz hzi
    obtain ⟨y,hy,hy'⟩ := hacc.inside i ⟨_,hz,hzi⟩
    have hz' := (at_ob.mp hy').2
    have he' := contains_of_cover (by omega) (sep_work hi) (List.mem_map_of_mem hy) hz' hzi
      (fun j hj => by
        obtain ⟨u,hu,hu'⟩ := hacc.inside _ ⟨z,hz,hj⟩
        exact has_loc.mpr ⟨u,hu,(at_ob.mp hu').2⟩)
    cases y with
    | wd => contradiction
    | ob l h att => exact ho l h att hy _ hz he'.1 he'.2 ((mem_Icc.mp hzi).1.trans (mem_Icc.mp hzi).2)
  refine ⟨by simpa [Block.work,hv,words,List.filterMap_map] using he,
    hc b List.mem_cons_self,hn,?_⟩
  intro i h
  obtain ⟨y,hy,hy'⟩ := has_loc.mp (hacc.cover i h)
  cases y with
  | wd u => exact ⟨u,mem_words hy,hy'⟩
  | ob l r att =>
    obtain ⟨z,hz,hz'⟩ := hacc.paid _ h ⟨_,hy,mem_Icc.mp hy'⟩
    exact (hn _ (support_bound (sentinel_reach L p x ha).1 _ h) _ hz hz').elim


theorem clean_advance (_hg : 2 ≤ g) (hi : SC.Phi.Inv g a.work)
    (hr : r ∈ moves g a.work) (hn : SC.Phi.Inv g r.work)
    (ht : ∀ y ∈ r.work, y.hi ≤ t) {j : ℕ} (hc : Clean (advance g ∅ a r j)) :
    Clean a ∧ ∃ v, r.result = .wd v := by
  let l : Layer d := ⟨a.work, fun _ _ => 0, []⟩
  have he : ∃ v, r.result = .wd v := by
    cases hy : r.result with
    | wd v => exact ⟨_,rfl⟩
    | ob u v att =>
      obtain ⟨hl,hh⟩ := Coordinates.hull_ok (l := l) hi hr hn hy
      have hm : r.hull.1 ∈ region r.hull := mem_Icc.mpr ⟨le_rfl,hl⟩
      obtain ⟨y,hy',hy''⟩ := hh _ hm
      have hti : r.hull.1 ≤ t := (mem_Icc.mp (at_ob.mp hy'').2).2.trans (ht _ hy')
      have hob : isOb r.result = true := by rw [hy]; rfl
      have hmem : Has (advance g ∅ a r j).walls r.hull.1 := by
        change Has (r.walls g t a.walls) _
        rw [Move.walls,if_pos hob]
        exact cover_spans _ (mem_biUnion.mpr ⟨_,List.mem_toFinset.mpr List.mem_cons_self,hm⟩) hti
      obtain ⟨z,hz,hz'⟩ := hmem
      exact (hc _ hti _ hz hz').elim
  refine ⟨?_,he⟩
  obtain ⟨v,hy⟩ := he
  simpa only [Clean,advance,Move.walls,hy,isOb,Bool.false_eq_true,if_false] using hc

theorem clean_steps (hd : 2 ≤ d) (L : Plan d) (p : Par) (x : Instc d)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) {n : ℕ} {a : Replay d x.t}
    (ha : a ∈ sentinel L p x n) (hc : Clean a) :
    (∀ e ∈ a.steps, ∃ v ∈ words a.work, e.origin ∈ Icc v.s v.e) ∧
    (∀ z ∈ a.fixed, Disjoint (support p.R a.src) (Icc z.1 z.2)) := by
  induction n generalizing a with
  | zero =>
    have hacc := accounts hd p x L hr hg ha
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
    refine ⟨by simp [start,beginReplay],?_⟩
    intro z hz
    apply disjoint_left.mpr
    intro i h h'
    have hb : ∀ i ∈ insert 0 (insert x.t (∅ : Finset ℕ)), i ≤ x.t := by simp
    have ho := Coordinates.fixed_covered (by omega : 1 ≤ L.block.g) hb
      (mem_insert_self ..) (mem_insert_of_mem (mem_insert_self ..)) hs
      (R := p.R) hz _ h'
    obtain ⟨u,hu,hu'⟩ := hacc.paid _ h ho
    exact hc _ (support_bound hs _ h) _ hu hu'
  | succ n ih =>
    have hn := (sentinel_valid L p x hr hg ha).1
    have ht := time_bound L p x hr hg ha
    rw [sentinel_succ] at ha
    obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp ha
    unfold reduce at h
    split at h
    · obtain ⟨⟨r,j⟩,hj,rfl⟩ := List.mem_map.mp h
      have hm : r ∈ moves L.block.g b.work :=
        List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hj)
      have hi := (sentinel_valid L p x hr hg hb).1
      obtain ⟨hc',v,hv⟩ := clean_advance hg hi hm hn ht hc
      obtain ⟨he,hf⟩ := ih hb hc'
      refine ⟨?_,hf⟩
      let l : Layer d := ⟨b.work, fun _ _ => 0, []⟩
      have hval : Coordinates.Valid {b.src with centered := ∅} l :=
        ⟨fun _ _ _ _ _ _ => rfl,by simp,by simp [l]⟩
      obtain ⟨hlo,hhi,hleft,hright⟩ := (Coordinates.result_move hd hg hi hval hm).1
      have hw := (focus_spec (Coordinates.move_focus (l := l) hm).1).1
      change b.work = _ at hw
      have hh := hi.gap
      rw [hw] at hh
      obtain ⟨hl,hu⟩ := gap_win hh
      have hse : r.word.s ≤ r.word.e := hi.lohi (.wd r.word) (by rw [hw]; simp)
      have hw' : b.work = front r ++ eaten r ++ back r := window hw
      intro e h
      have old : ∃ u, .wd u ∈ b.work ∧ e.origin ∈ Icc u.s u.e := by
        rcases List.mem_append.mp h with h|h
        · obtain ⟨u,hu,he⟩ := he _ h
          refine ⟨u,?_,he⟩
          obtain ⟨y,hy,hy'⟩ := List.mem_filterMap.mp hu
          cases y <;> simp at hy'
          exact hy' ▸ hy
        · rw [List.mem_singleton.mp h]
          exact ⟨r.word,by rw [hw]; simp,mem_Icc.mpr ⟨le_rfl,hse⟩⟩
      obtain ⟨u,hu',he'⟩ := old
      change ∃ w ∈ words r.work, _
      rw [new_list]
      rw [hw'] at hu'
      rcases List.mem_append.mp hu' with h|h
      · rcases List.mem_append.mp h with h|h
        · exact ⟨u,mem_words (by simp [h]),he'⟩
        refine ⟨v,mem_words (by simp [hv]),?_⟩
        rw [mem_Icc] at he' ⊢
        have bounds : r.result.lo ≤ (Item.wd u).lo ∧ (Item.wd u).hi ≤ r.result.hi := by
          simp only [eaten,List.mem_append,List.mem_singleton] at h
          rcases h with (h|h)|h
          · split at h
            · rename_i hj'
              rw [List.mem_singleton.mp h,hleft hj']
              exact ⟨le_rfl,by omega⟩
            · contradiction
          · rw [h]; exact ⟨hlo,hhi⟩
          · split at h
            · rename_i hj'
              rw [List.mem_singleton.mp h,hright hj']
              exact ⟨by omega,le_rfl⟩
            · contradiction
        rw [hv] at bounds
        exact ⟨bounds.1.trans he'.1,he'.2.trans bounds.2⟩
      · exact ⟨u,mem_words (by simp [h]),he'⟩
    · rw [List.mem_singleton.mp h] at hc ⊢
      exact ih hb hc

end CritFPTAS.CA1V2J.P23
end

/-! # P23. Replay at a free singleton

The decoder argument follows P7_Frontier, applied here to the independent
D9 spin tables. The support proof specializes P3_Support after removing
the scalar priority product. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P23
open Finset CA2 SC.Phi SC.Words D3
open SC.Phi.N.lemmaB_inj_aux

variable {d g t : ℕ}
set_option maxHeartbeats 1000000

private def lab (hd : 2 ≤ d) (i : ℕ) : Fin (d-1) :=
  if h : i < d - 1 then ⟨i,h⟩ else ⟨0,by omega⟩

private def direction (n : ℕ) : Dir := if n = 1 then .R else .L

private def pop (hd : 2 ≤ d) : Tape → Option (Ev d × Tape)
  | 1 :: u => some (.rowA,u)
  | 2 :: u => some (.rowB0,u)
  | 3 :: a :: j :: u => some (.rowB1 a (lab hd j),u)
  | 4 :: u => some (.rowB2,u)
  | 5 :: u => some (.rowB3,u)
  | 6 :: u => some (.rowC0,u)
  | 7 :: j :: a :: k :: u => some (.rowC1 (lab hd j) a (lab hd k),u)
  | 8 :: j :: u => some (.rowC2 (lab hd j),u)
  | 9 :: a :: j :: u => some (.rowC3 a (lab hd j),u)
  | 10 :: u => some (.rowC4,u)
  | 11 :: j :: u => some (.rowD1 (lab hd j),u)
  | 12 :: u => some (.rowD2,u)
  | 13 :: j :: u => some (.rowE1 (lab hd j),u)
  | 14 :: u => some (.rowE2,u)
  | 15 :: u => some (.sM,u)
  | 16 :: a :: b :: n :: u =>
    some (.sD ((u.take n).map (lab hd)) (decide (a = 1)) (decide (b = 1)),u.drop n)
  | 17 :: u => some (.sTp,u)
  | 18 :: u => some (.sTm,u)
  | 19 :: i :: a :: j :: u => some (.succ (direction i) a (lab hd j),u)
  | 20 :: i :: a :: u => some (.exh (direction i) a,u)
  | 21 :: i :: a :: u => some (.absorb (direction i) a,u)
  | 22 :: i :: u => some (.attach (direction i),u)
  | _ => none

private theorem pop_event (hd : 2 ≤ d) (e : Ev d) (u : Tape) :
    pop hd (eventTape e ++ u) = some (e,u) := by
  have hl (j : Fin (d-1)) : lab hd j.val = j := by simp [lab,j.isLt]

  have hr (i : Dir) : direction (decide (i = .R)).toNat = i := by cases i <;> rfl
  have hs (js : List (Fin (d-1))) : (js.map Fin.val ++ u).take js.length = js.map Fin.val ∧
      (js.map Fin.val ++ u).drop js.length = u := by
    have h := List.length_map (f := Fin.val) (as := js)
    exact ⟨by rw [← h,List.take_left],by rw [← h,List.drop_left]⟩
  have hj : lab hd ∘ (@Fin.val (d-1)) = id := funext hl
  cases e <;> simp [eventTape,evTag,pop,hl,hr,fun js => (hs js).1,
    fun js => (hs js).2,List.map_map,hj]

private theorem events_injective (hd : 2 ≤ d) :
    Function.Injective (fun es : List (Ev d) => es.flatMap eventTape) := by
  intro es
  change ∀ ⦃fs : List (Ev d)⦄, es.flatMap eventTape = fs.flatMap eventTape → es = fs
  induction es with
  | nil =>
    intro fs
    cases fs with
    | nil => exact fun _ => rfl
    | cons e es =>
      intro h
      have hh := congrArg (pop hd) h
      rw [List.flatMap_nil,List.flatMap_cons,pop_event] at hh
      cases hh
  | cons e es ih =>
    intro fs he
    have hh := congrArg (pop hd) he
    rw [List.flatMap_cons,pop_event] at hh
    cases fs with
    | nil => cases hh
    | cons f fs =>
      rw [List.flatMap_cons,pop_event,Option.some.injEq,Prod.mk.injEq] at hh
      exact congrArg₂ List.cons hh.1 (ih hh.2)

theorem record_events (b : Move d) (g i : ℕ) (P : Finset ℕ) :
    D4.events (b.record g P i) = b.events.flatMap eventTape := by
  simp [D4.events,Move.record,List.append_assoc]

theorem record_frontier (b : Move d) (g i : ℕ) (P : Finset ℕ) :
    D4.frontier (b.record g P i) = b.frontiers g P ++ b.runs.flatMap (b.query g) := by
  unfold D4.frontier
  simp only [Move.record,List.append_assoc,List.cons_append,List.nil_append]
  rw [← List.drop_drop]
  simp

private def test (g : ℕ) (s : Step) (c : Move d) : Bool :=
  let f := D4.frontier s
  decide (c.word.s = s.origin ∧ c.events.flatMap eventTape = D4.events s ∧
    c.gapL = f[8]?.getD 0 ∧ c.gapR = f[9]?.getD 0 ∧ c.extreme g = s.extreme ∧
    c.runs.map Run.entry = s.runs ∧ c.runs.flatMap (c.query g) = f.drop 22)

private theorem test_self (b : Move d) (g i : ℕ) (P : Finset ℕ) :
    test g (b.record g P i) {b with pre := [],post := []} = true := by
  unfold test
  rw [decide_eq_true_eq,record_events,record_frontier]
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

private theorem find_unique {α : Type} {l : List α} {x : α} {p : α → Bool}
    (hx : x ∈ l) (hp : p x = true) (hu : ∀ y ∈ l, p y = true → y = x) :
    l.find? p = some x := by
  cases h : l.find? p with
  | none => exact False.elim (List.find?_eq_none.mp h _ hx hp)
  | some y => rw [hu _ (List.mem_of_find?_eq_some h) (List.find?_some h)]

private theorem focus_three (b : Move d) (h : b.word.st.unfinished = true)
    (hr : b.right.isUnf = false) :
    focus [b.left,.wd b.word,b.right] = some ([],b.left,b.word,b.right,[]) := by
  have hw : (Item.wd b.word).isUnf = true := h
  unfold focus
  simp only [List.reverse_cons,List.reverse_nil,List.nil_append,List.cons_append,
    List.findIdx?_cons,hr,hw, Bool.false_eq_true,if_false,if_true]
  rfl

private theorem find_record (hd : 2 ≤ d) (g i : ℕ) (P : Finset ℕ)
    {b : Move d} {work : List (Item d)} (hm : b ∈ moves g work) :
    (moves g [b.left,.wd b.word,b.right]).find? (test g (b.record g P i)) =
      some {b with pre := [],post := []} := by
  obtain ⟨hf,he,hy⟩ := P3.Coordinates.move_focus (l := ⟨work,fun _ _ => 0,[]⟩) hm
  obtain ⟨_,hu,hr⟩ := focus_spec hf
  unfold moves
  rw [focus_three b hu (hr _ (by simp))]
  apply find_unique _ (test_self b g i P)
  · intro c hc ht
    obtain ⟨es,_,hc⟩ := List.mem_filterMap.mp hc
    obtain ⟨y,hn,rfl⟩ := Option.map_eq_some_iff.mp hc
    unfold test at ht
    have hh : es.flatMap eventTape = D4.events (b.record g P i) :=
      (of_decide_eq_true ht).2.1
    rw [record_events] at hh
    have hs := events_injective hd hh
    subst es
    rw [hy,Option.some.injEq] at hn
    subst y
    rfl
  · exact List.mem_filterMap.mpr ⟨b.events,he,Option.map_eq_some_iff.mpr ⟨_,hy,rfl⟩⟩

/-- The old event block determines the restricted step uniquely when
the stored frontiers reinstate both immediate neighbours. The full branch
number plays no part in the restricted search. -/
private theorem local_move (hd : 2 ≤ d) (g i : ℕ) (P : Finset ℕ) {b : Move d}
    {work localWork pre post : List (Item d)} {l r : Item d}
    (hm : b ∈ moves g work) (hf : focus localWork = some (pre,l,b.word,r,post))
    (hl : D4.neighbour (D4.frontier (b.record g P i)) 0 l = b.left)
    (hr : D4.neighbour (D4.frontier (b.record g P i)) 3 r = b.right) :
    D4.localMove g localWork (b.record g P i) = some {b with pre := pre,post := post} := by
  unfold D4.localMove
  rw [hf]
  let f := D4.frontier (b.record g P i)
  change ((moves g [D4.neighbour f 0 l,.wd b.word,D4.neighbour f 3 r]).find?
    (test g (b.record g P i))).bind (fun c => some {c with pre := pre,post := post}) = _
  rw [hl,hr]
  rw [find_record hd g i P hm]
  rfl

theorem local_move_self (hd : 2 ≤ d) (g i : ℕ) (P : Finset ℕ) {b : Move d}
    {work : List (Item d)} (hm : b ∈ moves g work) :
    D4.localMove g work (b.record g P i) = some b := by
  have hf := (P3.Coordinates.move_focus (l := ⟨work,fun _ _ => 0,[]⟩) hm).1
  apply local_move hd g i P hm hf
  · rw [record_frontier]
    cases b with
    | mk pre l w r post es y => cases l <;> rfl
  · rw [record_frontier]
    cases b with
    | mk pre l w r post es y => cases r <;> rfl

open AH ReadoutAsm

private theorem parse_blockers (a b : ℕ) (P : Finset ℕ) (u : Tape) :
    ((([a,b,P.card] ++ P.sort ++ u).drop 3).take
      (([a,b,P.card] ++ P.sort ++ u)[2]?.getD 0)).toFinset = P := by
  have h : P.sort.length = P.card := Finset.length_sort _
  simp only [List.cons_append,List.nil_append,List.drop_succ_cons,
    List.drop_zero,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]
  rw [← h,List.take_left]
  ext
  simp

theorem blockers_start (g R : ℕ) (P : Finset ℕ) (s : Source d t) :
    D4.blockers (D2.beginReplay g R P s) = insert 0 (insert t P) :=
  parse_blockers 0 t _ _

theorem blockers_restrict (g R : ℕ) (a : Replay d t) (b : D4.Block d) :
    D4.blockers (D4.restrictTo g R a b) = (D4.blockers a).filter (fun i => D4.inside b.span i) := by
  unfold D4.restrictTo D4.blockers
  simp only [D4.boundary,List.append_assoc]
  exact parse_blockers _ _ _ _

open D2 P3 P3.Coordinates
variable {s : Source d t} {a : D2.Span} {U : Finset ℕ} {R : ℕ}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
theorem initial_uses_spin (hs : s ∈ sources d t)
    (hu : support R s ⊆ U) (ha : Interval g t U a)
    (xs : List (Side d)) (ys : List (ℕ × FM))
    (hy : ∀ y ∈ ys, y = (a.2,FM.F))
    (hz : ∀ y ∈ ys, ∀ k : Fin t, y.1 = k.val → ¬ (D2.labels (row s k)).Nonempty) :
    Uses a.1 a.2 xs ys (D9.spinTable s a xs ys) := by
  intro σ τ hA hZ
  have val (i : ℕ) (hi : a.1 ≤ i) (hi' : i ≤ a.2) : σ.a i = τ.a i :=
    hA _ (by omega) (by omega) fun y h => by rw [hy y h]; exact hi'
  simp only [D9.spinTable]
  congr 1
  · congr 1
    · split
      · rw [val 0 (by omega) (Nat.zero_le _)]
      · rfl
    · apply prod_congr rfl
      intro k hk
      have hk' := (mem_filter.mp hk).2
      obtain ⟨hl,hr⟩ := mem_Icc.mp hk'
      have arm (j : ℕ) (hj : s.transition k = some j) :
          armVal d σ.a k.val j = armVal d τ.a k.val j := by
        rcases j with _ | _ | r
        · rfl
        · rfl
        · have h₁ := long_inside hs hu ha k hk' hj
          have h₂ := long_valid hs k hj
          simp only [armVal,val r h₁ (by omega)]
      unfold armWeight
      split
      · cases h : s.transition k with
        | none => rfl
        | some j => simp only [arm j h]
      · rename_i h
        have hn : σ.a (k.val+1) = τ.a (k.val+1) := by
          refine hA _ (by omega) (by omega) fun y hy' => ?_
          have he := hy y hy'
          subst y
          simp only
          by_contra hne
          exact h (by rw [show k.val = a.2 by omega]; exact hy')
        cases h : s.transition k with
        | none => rfl
        | some j => simp only [transitionVal,arm j h,val k.val hl hr,hn]
  · apply prod_congr rfl
    intro k hk
    obtain ⟨hl,hr⟩ := mem_Icc.mp (mem_filter.mp hk).2
    simp only [D9.sideProduct]
    apply prod_congr rfl
    intro j _
    split
    · rfl
    · rename_i hn
      by_cases he : selected (row s k j) = true
      · have hzero : σ.z k.val j = τ.z k.val j := by
          refine hZ _ _ hl hr (fun y h => ?_) hn
          have h' := hy y h
          apply lt_of_le_of_ne (by rw [h']; exact hr)
          intro hyk
          exact hz y h k hyk.symm ⟨j,mem_filter.mpr ⟨mem_univ _,he⟩⟩
        rw [val _ hl hr,hzero]
      · simp [sideVal,he]

theorem free_uses_spin (hs : s ∈ sources d t)
    (hu : support R s ⊆ U) (ha : Interval g t U a) :
    let v := freeWord R s a
    OnWord v (D9.spinTable s a (keptSides v.st) (keptForward v.st)) := by
  dsimp only [OnWord,freeWord]
  apply initial_uses_spin hs hu ha
  · unfold lastState
    split
    · dsimp only
      split <;> simp [keptForward]
    · simp [keptForward]
  · intro y hy k he
    unfold lastState at hy
    split at hy
    · dsimp only at hy
      split at hy <;> simp [keptForward] at hy
      subst y
      rename_i h hn
      have hk : k = ⟨a.2,h⟩ := Fin.ext he.symm
      rw [hk]
      exact hn
    · simp [keptForward] at hy
      subst y
      simp only at he
      omega



open P3.Cut

theorem restrict_all (hs : s ∈ sources d t)
    (hu : ∀ i ∈ support R s, D4.inside a i) : D4.restrictSource s a = s := by
  have hused (k : Fin t) (h : D4.inside a k.val ≠ true) :
      s.transition k = none ∧ ¬(D2.labels (row s k)).Nonempty := by
    have hn : ¬Used s k := fun h' => h (hu _ (used_mem hs _ h'))
    simpa [Used] using hn
  have hc : s.centered.filter (fun k => D4.inside a k.val) = s.centered :=
    filter_true_of_mem fun k hk => hu _ (used_mem hs _ (centered_used hs k hk))
  have hp : (s.initial && D4.inside a 0) = s.initial := by
    cases h : s.initial
    · rfl
    · have h' : 0 ∈ support R s := by
        apply mem_union_left; apply mem_union_left; apply mem_union_left
        simp [D2.optional,h]
      simp [hu _ h']
  have hf : (fun k : Fin t => if D4.inside a k.val then s.transition k else none) =
      s.transition := by
    funext k
    split
    · rfl
    · exact (hused k (by assumption)).1.symm
  have hv : (fun k : Fin t => if D4.inside a k.val then row s k else fun _ => (false,none)) =
      row s := by
    funext k
    split
    · rfl
    · rename_i h
      funext j
      have hn : selected (row s k j) ≠ true := fun h' =>
        (hused k h).2 ⟨j,mem_filter.mpr ⟨mem_univ _,h'⟩⟩
      rcases h' : row s k j with ⟨b,_|y⟩ <;> cases b <;> simp [selected,h'] at hn ⊢
  unfold D4.restrictSource
  rw [hc,hp,hf,hv]
  rw [← Recipe.all_map] at hs
  obtain ⟨⟨pin,f,e,v,C⟩,hr,rfl⟩ := List.mem_map.mp hs
  have he : (fun k : Fin t => if D4.inside a k.val then
      (decide (((branch (e k) (v k))[0]?) = some 1),
       decide (((branch (e k) (v k))[1]?) = some 1)) else (false,false)) = e := by
    funext k
    split
    · simp [branch]
    · rename_i h
      have h₁ : f k = none := (hused k h).1
      exact (show e k = (false,false) by
        simpa [h₁,endOpts] using (Recipe.mem_all.mp hr).flags k).symm
  have eq := funext (row_source pin f e v C)
  change source pin f _ (row (source pin f e v C)) C = source pin f e v C
  rw [eq]
  exact congrArg (fun z => source pin f z v C) he

variable (L : Plan d) (p : Par) (x : Instc d)

theorem local_clean (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {n : ℕ} {a : Replay d x.t} (ha : a ∈ sentinel L p x n) (hc : Clean a) :
    D4.blockers a = insert 0 (insert x.t ∅) ∧
    ∃ l, D9.layer L p {a with fixed := []} = some l ∧ l.work = a.work ∧ l.frozen = [] ∧
      Valid {a.src with centered := ∅} l := by
  induction n generalizing a with
  | zero =>
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
    let b := start L p x ∅ s
    let l : Layer d := ⟨b.work,fun u => D9.spinTable s (u.s,u.e) (keptSides u.st)
      (keptForward u.st),[]⟩
    have hb : D4.blockers b = insert 0 (insert x.t ∅) := blockers_start _ _ _ _
    refine ⟨hb,l,?_,rfl,rfl,?_,by simp,by simp [l]⟩
    · unfold D9.layer
      have hbb : D4.blockers {start L p x ∅ s with fixed := []} = insert 0 (insert x.t ∅) := hb
      rw [hbb]
      simp [b,start,beginReplay,l]
    · intro v hv
      obtain ⟨z,hz,he⟩ := List.mem_map.mp hv
      unfold item at he
      split at he
      · cases Item.wd.inj he
        exact free_uses_spin hs subset_union_left (mem_spans.mp hz)
      · contradiction
  | succ n ih =>
    have hn := (sentinel_valid L p x hr hg ha).1
    have ht := time_bound L p x hr hg ha
    rw [sentinel_succ] at ha
    obtain ⟨b,hb,h⟩ := List.mem_flatMap.mp ha
    unfold reduce at h
    split at h
    · obtain ⟨⟨r,j⟩,hj,rfl⟩ := List.mem_map.mp h
      have hm : r ∈ moves L.block.g b.work :=
        List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hj)
      have hi := (sentinel_valid L p x hr hg hb).1
      obtain ⟨hc',v,hv⟩ := clean_advance hg hi hm hn ht hc
      obtain ⟨hbl,l,hl,hw,hf,hval⟩ := ih hb hc'
      refine ⟨hbl,l.applyMove r,?_,?_,?_,?_⟩
      · have h := local_move_self hd L.block.g j (insert 0 (insert x.t ∅)) hm
        unfold D9.layer at hl ⊢
        simp only [advance,List.foldlM_append,List.foldlM_cons,List.foldlM_nil]
        unfold D4.blockers at hl ⊢
        simp only [hl]
        simp [hw]
        exact ⟨r,h,rfl⟩
      · simp only [Layer.applyMove,hv,advance]
      · simp only [Layer.applyMove,hv,hf]
      · rw [← hw] at hm hi
        exact hval.advance hi hm hn (by simp [Marks.Covered]) (result_move hd hg hi hval hm).2
    · rw [List.mem_singleton.mp h] at hc ⊢
      exact ih hb hc


theorem single_layer (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {a : Replay d x.t} (ha : a ∈ finals L p x ∅) (hc : Clean a)
    (hcov : ∀ i ∈ support p.R a.src, ∃ u ∈ words a.work, i ∈ Icc u.s u.e)
    (b : D4.Block d) (hin : ∀ u ∈ words a.work, b.span.1 ≤ u.s ∧ u.e ≤ b.span.2) :
    ∃ l, D9.layer L p (D4.restrictTo L.block.g p.R a b) = some l ∧
      l.frozen = [] ∧ ∀ v ∈ words a.work, OnWord v (l.free v) := by
  change a ∈ sentinel L p x (rounds L p x ∅) at ha
  have site (i : ℕ) (hi : ∃ u ∈ words a.work, i ∈ Icc u.s u.e) : D4.inside b.span i := by
    obtain ⟨u,hu,h⟩ := hi
    obtain ⟨hl,hr⟩ := hin _ hu
    exact decide_eq_true ⟨hl.trans (mem_Icc.mp h).1,(mem_Icc.mp h).2.trans hr⟩
  have hs := restrict_all (sentinel_reach L p x ha).1 (R := p.R)
    (fun i hi => site _ (hcov _ hi))
  obtain ⟨hstep,hfix⟩ := clean_steps hd L p x hr hg ha hc
  obtain ⟨hbl,l,hl,hw,hf,hv⟩ := local_clean L p x hd hr hg ha hc
  refine ⟨l,?_,hf,?_⟩
  · let r := D4.restrictTo L.block.g p.R a b
    have hP : insert 0 (insert x.t (D4.blockers r)) =
        insert 0 (insert x.t (D4.blockers {a with fixed := []})) := by
      change insert 0 (insert x.t (D4.blockers (D4.restrictTo _ _ _ _))) =
        insert 0 (insert x.t (D4.blockers a))
      rw [blockers_restrict,hbl]
      ext i
      simp
      tauto
    have hstep' : r.steps = a.steps :=
      List.filter_eq_self.mpr (fun e he => site _ (hstep _ he))
    have hfix' : r.fixed = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro z hz
      obtain ⟨hz,hz'⟩ := List.mem_filter.mp hz
      simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not] at hz'
      exact hz'.2 (hs.symm ▸ hfix _ hz)
    have hsrc : r.src = a.src := hs
    change D9.layer L p r = _
    unfold D9.layer at hl ⊢
    simp only [hsrc, hfix', hstep',beginReplay,hP]
    exact hl
  · intro v h
    apply hv.mult
    rw [hw]
    obtain ⟨y,hy,hy'⟩ := List.mem_filterMap.mp h
    cases y <;> simp at hy'
    exact hy' ▸ hy

end CritFPTAS.CA1V2J.P23
end

/-! # P23. Incidence positions in a one-block split

Recover both lists of potential rows before wiring. Static incidences
preserve their position through every projection. The product and block
identities are the specializations used in P6. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P23
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D4
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
set_option linter.unusedSectionVars false
variable {d t : ℕ}
private theorem stretch_eq (g R : ℕ) (a : Replay d t) (b : Block d) :
    stretch (restrictTo g R a b) = b.stretch := by
  change SC.Phi.words (b.stretch.map Item.wd ++ [b.terminal]).dropLast = _
  rw [List.dropLast_concat]
  unfold SC.Phi.words
  simp [List.filterMap_map]

private theorem terminal_eq (g R : ℕ) (a : Replay d t) (b : Block d) :
    terminal (restrictTo g R a b) = b.terminal := by
  change (b.stretch.map Item.wd ++ [b.terminal]).getLast?.getD _ = _
  simp

private theorem product_spec {α : Type} {menus : List (List α)} {l : List α}
    (h : l ∈ D4.product menus) :
    l.length = menus.length ∧ ∀ z ∈ l, ∃ s ∈ menus, z ∈ s := by
  induction menus generalizing l with
  | nil => simp [D4.product] at h; simp [h]
  | cons s ss ih =>
    rw [D4.product] at h
    obtain ⟨y,hy,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
    obtain ⟨hl,he⟩ := ih hr
    refine ⟨by rw [List.length_cons,List.length_cons,hl], ?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact ⟨s,List.mem_cons_self ..,hy⟩
    · obtain ⟨u,hu,hz⟩ := he z hz
      exact ⟨u,List.mem_cons_of_mem _ hu,hz⟩

private theorem product_origin {α β : Type} {f : α → List β}
    {xs : List α} {ys : List β} (h : ys ∈ D4.product (xs.map f)) {y : β} (hy : y ∈ ys) :
    ∃ a ∈ xs, y ∈ f a := by
  obtain ⟨s,hs,hy⟩ := (product_spec h).2 y hy
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hs
  exact ⟨a,ha,hy⟩

variable {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}


private theorem proj_rows (I : IRec d) (qs : List (Inc d)) : D4.rows (project I qs) = qs := by
  change (qs.map Prod.fst).zip (qs.map Prod.snd) = _
  induction qs <;> simp_all

private theorem static_term {s : Fin d} {dir : Bool} {gap : ℕ} {r z : RowD}
    (hm : z ∈ terms L x w s dir gap r) (ht : z.term = .static) :
    z.pos = r.pos ∧ z.ch = r.ch := by
  unfold terms at hm
  dsimp only at hm
  rcases List.mem_cons.mp hm with rfl | hm
  · exact ⟨rfl,rfl⟩
  rcases List.mem_append.mp hm with hc|hc
  · cases he : r.ch <;> simp only [he] at hc
    case fore =>
      rcases List.mem_append.mp hc with h|h
      · split at h
        · contradiction
        · rw [List.mem_singleton.mp h] at ht; contradiction
      · obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
        rcases List.mem_cons.mp h with rfl|h
        · contradiction
        · rw [List.mem_singleton.mp h] at ht; contradiction
    case stop =>
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp hc
      contradiction
    all_goals
      rcases List.mem_cons.mp hc with rfl|hc
      · contradiction
      · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hc
        contradiction
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp hc
    contradiction

private theorem alt_row {N : ℕ} {dir : Bool} {r z : RowD} (hz : z ∈ alternatives N dir r) :
    z.pos = r.pos ∧ z.ch = r.ch := by
  rw [alternatives,List.mem_cons] at hz
  rcases hz with rfl|hz
  · exact ⟨rfl,rfl⟩
  split at hz
  · obtain ⟨_,_,h⟩ := List.mem_flatMap.mp hz
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨rfl,rfl⟩
    · rw [List.mem_singleton.mp h]; exact ⟨rfl,rfl⟩
  · contradiction

private theorem out_ch {i : ℕ} {s : Fin d} {r : RowD} (hm : r ∈ outputs x w i s) :
    r.ch ≠ .fore ∧ r.ch ≠ .stop := by
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp hm
  rcases List.mem_cons.mp h with rfl|h
  · exact ⟨(by intro h; cases h),(by intro h; cases h)⟩
  obtain ⟨_,_,h⟩ := List.mem_flatMap.mp h
  rcases List.mem_cons.mp h with rfl|h
  · exact ⟨(by intro h; cases h),(by intro h; cases h)⟩
  obtain ⟨⟨_,_⟩,_,h⟩ := List.mem_filterMap.mp h
  dsimp only at h
  split at h
  · contradiction
  · cases h; exact ⟨(by intro h; cases h),(by intro h; cases h)⟩

private theorem slot_pos {i j : ℕ} {s : Fin d} {n : Option (TieName d)} {q : Inc d}
    (hm : q ∈ atSlot L x w j i n s) (hs : q.1.isStatic) :
    q.1.ch = .fore ∧ q.1.pos = i := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
  change r.isStatic = true at hs
  simp only [RowD.isStatic,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at hs
  obtain ⟨z,hz,hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨a,ha,hz⟩ := List.mem_flatMap.mp hz
  obtain ⟨hp,hc⟩ := static_term hr hs.1.1.1
  obtain ⟨hp',hc'⟩ := alt_row hz
  rcases List.mem_cons.mp ha with rfl|ha
  · exact ⟨hc.trans hc',hp.trans hp'⟩
  · have h := out_ch ha
    rw [hc,hc'] at hs
    exact (hs.2.elim h.1 h.2).elim

private theorem side_pos {h : Replay d x.t} {u : WWord d} {r : Role} {a : Side d} {q : Inc d}
    (hm : q ∈ sideMenu L x w h u r a) (hs : q.1.isStatic) :
    q.1.ch = .fore ∧ q.1.pos = a.piv := by
  unfold sideMenu at hm
  split at hm
  · obtain ⟨_,_,hm⟩ := List.mem_flatMap.mp hm
    exact slot_pos hm hs
  · contradiction

def Positioned (v : WWord d) (q : Inc d) : Prop :=
  q.1.ch = .fore ∧ v.s ≤ q.1.pos ∧ q.1.pos ≤ v.e ∧
    (kindOf v.st = .D → q.1.pos = mark (.wd v))

private theorem terminal_pos {h : Replay d x.t} {s : Fin d} {l : List (Inc d)}
    {q : Inc d} {v : WWord d} (hv : terminal h = .wd v) (hp : v.StPos)
    (hl : l ∈ terminalRows L x w h s) (hq : q ∈ l) (hs : q.1.isStatic) : Positioned v q := by
  unfold terminalRows at hl
  rw [hv] at hl
  unfold Positioned mark
  unfold WWord.StPos at hp
  cases he : v.st <;> simp only [he,kindOf,WSt.cdPiv,Option.getD_some,Option.getD_none] at hl hp ⊢
  all_goals try contradiction
  case CD i =>
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hl
    cases List.mem_singleton.mp hq
    obtain ⟨hc,he'⟩ := slot_pos hr hs
    exact ⟨hc,he' ▸ hp.1,he' ▸ hp.2,fun _ => he'⟩
  case CP a =>
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hl
    cases List.mem_singleton.mp hq
    obtain ⟨hc,he'⟩ := side_pos hr hs
    rw [he']
    exact ⟨hc,hp.1,hp.2,by simp⟩
  case CO a b =>
    obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp hl
    obtain ⟨u,hu,h⟩ := List.mem_filterMap.mp h
    split at h
    · cases h
      rcases List.mem_cons.mp hq with rfl|hq
      · obtain ⟨hc,he'⟩ := side_pos hr hs
        rw [he']
        exact ⟨hc,hp.2.1,hp.2.2.1,by simp⟩
      · cases List.mem_singleton.mp hq
        obtain ⟨hc,he'⟩ := side_pos hu hs
        rw [he']
        exact ⟨hc,hp.2.2.2.1,hp.2.2.2.2,by simp⟩
    · contradiction


private theorem arrows_static {ds : List (Declaration x.V)} {rs : List (Inc d)} {q y : Inc d}
    (hm : y ∈ arrows x w ds rs q) (hs : y.1.isStatic) : y = q := by
  have ht : y.1.tgt = none := by
    simp only [RowD.isStatic,Bool.and_eq_true,Option.isNone_iff_eq_none] at hs
    exact hs.1.2
  unfold arrows at hm
  split at hm
  · obtain ⟨z,_,hz⟩ := List.mem_filterMap.mp hm
    unfold matchInput at hz
    obtain ⟨⟨_,_⟩,_,hz⟩ := Option.bind_eq_some_iff.mp hz
    obtain ⟨⟨_,_⟩,_,hz⟩ := Option.bind_eq_some_iff.mp hz
    obtain ⟨_,_,hz⟩ := Option.bind_eq_some_iff.mp hz
    cases hz
    contradiction
  split at hm
  · split at hm
    · obtain ⟨z,_,hz⟩ := List.mem_filterMap.mp hm
      unfold land at hz
      obtain ⟨_,_,hz⟩ := Option.bind_eq_some_iff.mp hz
      obtain ⟨⟨_,_⟩,_,hz⟩ := Option.bind_eq_some_iff.mp hz
      cases hz
      contradiction
    · contradiction
  exact List.mem_singleton.mp hm

private theorem front_pos {I : IRec d} {l : List (Inc d)} {q : Inc d}
    (hl : l ∈ product (stopMenus L x w I)) (hq : q ∈ l) (hs : q.1.isStatic) :
    q.1.ch = .stop ∧ q.2.nm = none ∧ q.1.pos ∈ I.strPiv := by
  obtain ⟨ij,hij,h⟩ := product_origin hl hq
  unfold stopped at h
  dsimp only at h
  split at h
  · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp h
    change r.isStatic = true at hs
    simp only [RowD.isStatic,Bool.and_eq_true,decide_eq_true_eq] at hs
    obtain ⟨hp,hc⟩ := static_term hr hs.1.1.1
    refine ⟨hc,rfl,?_⟩
    change r.pos ∈ _
    rw [hp]
    exact (List.of_mem_zip hij).1
  · contradiction

structure Decoded (I : Part d t) (b : Block d) (v : WWord d) : Prop where
  word : b.terminal = .wd v
  term : terminal I.hist = .wd v
  first : I.recd.base.first = b.span.1
  last : I.recd.base.last = v.e
  core : I.recd.base.term = v.toRec
  kind : I.recd.base.tkind = kindOf v.st
  time : I.recd.base.tmark = mark (.wd v)
  piv : I.recd.base.strPiv = b.stretch.map fun u => u.st.cdPiv.getD 0
  rows : v.StPos → ∀ q ∈ D4.rows I.recd, q.1.term = .static ∧
    ((q.1.ch = .stop ∧ q.2.nm = none ∧ q.1.pos ∈ I.recd.base.strPiv) ∨ Positioned v q)

theorem decode {I : Part d x.t} (hi : I ∈ D9.singles L p x)
    (hs : I.recd.base.implicitShape = true) :
    ∃ a ∈ finals L p x ∅, ∃ b, [b] ∈ group L.block.g a a.work [] ∧
      I.hist = restrictTo L.block.g p.R a b ∧ ∃ v, Decoded I b v := by
  classical
  obtain ⟨a,ha,h⟩ := (D9.mem_singles L p x I).mp hi
  unfold split at h
  split at h
  · contradiction
  split at h
  · simp at h
  obtain ⟨bs,hbs,hm⟩ := List.mem_flatMap.mp h
  obtain ⟨w,_,hw⟩ := mem_biUnion.mp (mem_toList.mp (List.mem_filter.mp hm).1)
  obtain ⟨fs,hfs,hw⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hw)
  obtain ⟨wired,hwired,he⟩ := List.mem_filterMap.mp hw
  dsimp only at he
  split at he
  · have eq := Option.some.inj he
    have hl := congrArg List.length eq
    rw [List.length_map,(product_spec hwired).1,List.length_map,
      (product_spec hfs).1,List.length_map,List.length_map] at hl
    obtain ⟨b,rfl⟩ := List.length_eq_one_iff.mp hl
    have hi' : I ∈ wired.map (emit L x w (matrix wired)) := by rw [eq]; simp
    obtain ⟨G,hG,rfl⟩ := List.mem_map.mp hi'
    obtain ⟨F,hF,hG'⟩ := product_origin hwired hG
    obtain ⟨r,hr,hF'⟩ := product_origin hfs hF
    cases List.mem_singleton.mp hr
    obtain ⟨s,_,hf⟩ := List.mem_flatMap.mp hF'
    obtain ⟨front,hfront,ht⟩ := List.mem_flatMap.mp hf
    obtain ⟨back,hback,rfl⟩ := List.mem_map.mp ht
    obtain ⟨qs,hq,rfl⟩ := List.mem_map.mp hG'
    let r := restrictTo L.block.g p.R a b
    let J := skeleton p.R r s
    change ((project J qs).base.implicitShape = true) at hs
    simp only [IRec.implicitShape,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hs
    have hk : D4.kind (terminal r) ≠ .wall := hs.1.1.1
    have h₁ : terminal r = b.terminal := terminal_eq ..
    have h₂ : stretch r = b.stretch := stretch_eq ..
    rw [h₁] at hk
    cases hv : b.terminal with
    | ob => rw [hv] at hk; exact (hk rfl).elim
    | wd v =>
      have hu := h₁.trans hv
      refine ⟨a,ha,b,hbs,rfl,v,hv,hu,?_,?_,?_,?_,?_,?_,?_⟩
      · change J.first = b.span.1
        simp only [J,skeleton,IRec.first,hu,h₂,Block.span,hv]
        cases b.stretch <;> rfl
      · change J.term.e = v.e
        simp only [J,skeleton,hu]; rfl
      · change J.term = v.toRec
        simp only [J,skeleton,hu]; rfl
      · change J.tkind = _
        simp only [J,skeleton,hu]; rfl
      · change J.tmark = _
        simp only [J,skeleton,hu]
      · change J.strPiv = _
        simp only [J,skeleton,h₂]
      · intro hp q hy
        change q ∈ D4.rows (project J qs) at hy
        rw [proj_rows] at hy
        have hz := hs.1.1.2 q.1 (List.mem_map_of_mem hy)
        have hz' := hz
        simp only [RowD.isStatic,Bool.and_eq_true,decide_eq_true_eq] at hz'
        refine ⟨hz'.1.1.1,?_⟩
        obtain ⟨z,hz₀,hy'⟩ := product_origin hq hy
        have hzq := arrows_static hy' hz
        subst z
        change q ∈ D4.rows (project J (front ++ back)) at hz₀
        rw [proj_rows] at hz₀
        rcases List.mem_append.mp hz₀ with h|h
        · exact .inl (front_pos (I := J) hfront h hz)
        · exact .inr (terminal_pos hu hp hback h hz)
  · contradiction

end CritFPTAS.CA1V2J.P23
end
