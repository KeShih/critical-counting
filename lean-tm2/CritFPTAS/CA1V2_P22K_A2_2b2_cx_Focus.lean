import CritFPTAS.CA1V2_P22K_A2_2b2_cx_Start
import CritFPTAS.CA1V2_P22K_A2_2b2_cx_Move

/-! The nearest two occupied sites determine the menu. See words.md:142. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A22.Back
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words P21 P21.Path P3.Cut
open SC.Phi.N.lemmaB_inj_aux P7.Shuffle P16.altAgy.W2
open private P4.Has P4.region P4.Apart P4.contains_of_cover P4.compare_spans
  P4.Account P4.Account.inside P4.accounts P4.cover_spans P4.at_ob P4.Ob
  from CritFPTAS.CA1V2_P4
open private P21.Path.move_spec from CritFPTAS.CA1V2_P21_Path
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
variable {d m t g R : ℕ} {P : Finset ℕ} {L : Plan d} {p : Par} {x : Instc d}
  {w : Word d x.t} {bs cs : List (D4.Block d)}

open private P4.front P4.back P4.stays from CritFPTAS.CA1V2_P4
variable {a b c : CA2.Replay d t} {l r : Item d} {v : WWord d}
  {pre post : List (Item d)}

theorem pair_items {α : Type} {p : α → α → Prop} {xs : List α}
    (h : xs.Pairwise p) {x y} (hx : x ∈ xs) (hy : y ∈ xs) :
    x = y ∨ p x y ∨ p y x := by
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hy
  rcases lt_trichotomy i j with h'|rfl|h'
  · exact .inr (.inl (h.rel_get_of_lt h'))
  · exact .inl rfl
  · exact .inr (.inr (h.rel_get_of_lt h'))

theorem Good.point (h : Good g P a) {x y : Item d} (hx : x ∈ a.work) (hy : y ∈ a.work)
    {n : ℕ} (hi : n ∈ Icc x.lo x.hi) (hj : n ∈ Icc y.lo y.hi) : x = y := by
  rw [mem_Icc] at hi hj
  rcases pair_items (P3.separated h.inv.gap h.inv.lohi) hx hy with he|he|he
  · exact he
  · omega
  · omega

theorem Joint.face_at (h : Joint a b c) (ha : Good g P a) (hc : Good g P c)
    (hs : Remote g bs cs) (hb : Covers cs b)
    {n : ℕ} (hn : InBlocks bs n) {i j : Item d} (hi : i ∈ a.work) (hj : j ∈ c.work)
    (hi' : n ∈ Icc i.lo i.hi) (hj' : n ∈ Icc j.lo j.hi) :
    face i = face j := by
  cases i with
  | wd v =>
    rw [hc.point ((h.1 v).mpr (Or.inl hi)) hj hi' hj']
  | ob =>
    cases j with
    | ob => rfl
    | wd v =>
      rcases (h.1 v).mp hj with hh|hh
      · cases ha.point hi hh hi' hj'
      have := hs hn (hb.free v hh _ hj')
      omega

structure Focused (g : ℕ) (P : Finset ℕ) (a : CA2.Replay d t) (l : Item d) (v : WWord d)
    (r : Item d) : Prop where
  left : l ∈ a.work
  right : r ∈ a.work
  word : Item.wd v ∈ a.work
  unf : v.st.unfinished = true
  last : ∀ u, Item.wd u ∈ a.work → u.st.unfinished = true → u = v ∨ u.s < v.s
  gapL : l.hi + g < v.s
  gapR : v.e + g < r.lo
  closestL : ∀ n, Mark P a n → n < v.s → n ≤ l.hi
  closestR : ∀ n, Mark P a n → v.e < n → r.lo ≤ n

theorem Good.focused (h : Good g P a) (hf : focus a.work = some (pre,l,v,r,post)) :
    Focused g P a l v r := by
  obtain ⟨he,hv,hr⟩ := focus_spec hf
  have hp := P3.separated h.inv.gap h.inv.lohi
  have h₀ : ∀ i ∈ pre, i.hi + g < l.lo := by
    rw [he] at hp
    exact fun i hi => (List.pairwise_append.mp hp).2.2 i hi _ List.mem_cons_self
  have h₁ : ∀ i ∈ post, r.hi + g < i.lo := by
    rw [he] at hp
    exact (List.pairwise_cons.mp (List.pairwise_cons.mp
      (List.pairwise_cons.mp (List.pairwise_append.mp hp).2.1).2).2).1
  have hl : l ∈ a.work := by rw [he]; simp
  have hr' : r ∈ a.work := by rw [he]; simp
  have ord := h.inv.lohi _ hl
  have ord' := h.inv.lohi _ hr'
  have hgaps := h.inv.gap
  rw [he] at hgaps
  obtain ⟨hgl,hgr⟩ := gap_win hgaps
  have ho : v.s ≤ v.e := h.inv.lohi (.wd v) (by rw [he]; simp)
  refine ⟨hl,hr',by rw [he]; simp,hv,?_,hgl,hgr,?_,?_⟩
  · intro u hu hun
    have hu' : u.s ≤ u.e := h.inv.lohi _ hu
    rw [he] at hu
    rcases List.mem_append.mp hu with hu|hu
    · have : u.e + g < l.lo := h₀ _ hu
      right; omega
    rcases List.mem_cons.mp hu with e|hu
    · subst l
      change u.e + g < v.s at hgl
      right; omega
    rcases List.mem_cons.mp hu with e|hu
    · exact .inl (Item.wd.inj e)
    exact (Bool.noConfusion ((hr _ hu).symm.trans hun))
  all_goals
    intro n hn ht
    obtain ⟨y,hy,hy'⟩ := h.mark hn
    rw [mem_Icc] at hy'
    rw [he] at hy
    rcases List.mem_append.mp hy with hy|hy
    · have := h₀ _ hy; omega
    rcases List.mem_cons.mp hy with rfl|hy
    · omega
    rcases List.mem_cons.mp hy with rfl|hy
    · change v.s ≤ n ∧ n ≤ v.e at hy'
      omega
    rcases List.mem_cons.mp hy with rfl|hy
    · omega
    have := h₁ _ hy
    omega


open private enabled_step from CritFPTAS.CA1V2_P22K_A2_2b2_cx_Order
open private P4.eaten from CritFPTAS.CA1V2_P4

structure Aligned (u u' : D3.Move d) : Prop where
  word : u.word = u'.word
  events : u.events = u'.events
  left : jLE u.events = true → Matches Item.hi u.left u'.left
  right : jRE u.events = true → Matches Item.lo u.right u'.right

theorem Joint.move (h : Joint a b c) (hd : 2 ≤ d) (ha : Good g P a) (hc : Good g P c)
    (hs : Remote g bs cs) (hb : Covers cs b) {z : Path.Choice d}
    (hz : z ∈ (D3.moves g a.work).zipIdx)
    (hh : ∀ i ∈ P4.region z.1.hull, InBlocks bs i)
    (hf : focus c.work = some (pre,l,z.1.word,r,post)) :
    ∃ z' ∈ (D3.moves g c.work).zipIdx, Aligned z.1 z'.1 := by
  let u := z.1
  have hm : u ∈ D3.moves g a.work := branch_mem hz
  obtain ⟨hf₀,he,hy⟩ := P21.Path.move_spec hm
  have h₀ := ha.focused hf₀
  have h₁ := hc.focused hf
  have h₂ := swept_span hd ha.sound.1 ha.inv hm
  obtain ⟨hlo,hhi,hel,her⟩ := edge hd ha.sound.1 ha.inv hf₀ he hy
  have hl : u.left.hi ≤ l.hi := h₁.closestL _ ((h.mark hb).1 (ha.edges h₀.left).2)
    (lt_of_le_of_lt (Nat.le_add_right ..) h₀.gapL)
  have hr : r.lo ≤ u.right.lo := h₁.closestR _ ((h.mark hb).1 (ha.edges h₀.right).1)
    (lt_of_le_of_lt (Nat.le_add_right ..) h₀.gapR)
  have g₁ : l.hi + g < u.word.s := h₁.gapL
  have g₂ : u.word.e + g < r.lo := h₁.gapR
  have ho : u.word.s ≤ u.word.e := ha.inv.lohi _ h₀.word
  have ha₁ := ha.inv.lohi _ h₀.left
  have ha₂ := ha.inv.lohi _ h₀.right
  have hhit : u.hull.1 ≤ u.word.s ∧ u.word.s ≤ u.hull.2 := h₂.hit
  have hword : u.word.e ≤ u.hull.2 :=
    (h₂.within _ (by simp [P4.eaten])).2
  have ini (n) (hn : u.hull.1 ≤ n ∧ n ≤ u.hull.2) : InBlocks bs n :=
    hh n (mem_Icc.mpr hn)
  have leq : l.hi = u.left.hi ∨ l.hi + g < u.hull.1 := by
    rcases (h.mark hb).2 (hc.edges h₁.left).2 with hm|hm
    · exact .inl (le_antisymm (h₀.closestL _ hm (by omega)) hl)
    right
    by_cases hi : u.hull.1 ≤ l.hi
    · have := hs (ini l.hi (by omega)) hm
      omega
    have := hs (ini u.hull.1 (by omega)) hm
    omega
  have req : r.lo = u.right.lo ∨ u.hull.2 + g < r.lo := by
    rcases (h.mark hb).2 (hc.edges h₁.right).1 with hm|hm
    · exact .inl (le_antisymm hr (h₀.closestR _ hm (by omega)))
    right
    by_cases hi : r.lo ≤ u.hull.2
    · have := hs (ini r.lo (by omega)) hm
      omega
    have := hs (ini u.hull.2 (by omega)) hm
    omega
  have left (hj : jLE u.events = true) : Matches Item.hi u.left l := by
    have ie : u.hull.1 ≤ u.left.hi := by
      unfold D3.Move.hull
      simp only [hj,Bool.true_and,hel hj]
      split <;> first | exact le_rfl | exact ha₁
    have eq : u.left.hi = l.hi := by omega
    refine ⟨eq,h.face_at ha hc hs hb (ini u.left.hi (by omega)) h₀.left h₁.left
      (mem_Icc.mpr ⟨ha₁,le_rfl⟩) ?_⟩
    rw [eq]; exact mem_Icc.mpr ⟨hc.inv.lohi _ h₁.left,le_rfl⟩
  have right (hj : jRE u.events = true) : Matches Item.lo u.right r := by
    have ie : u.right.lo ≤ u.hull.2 := by
      unfold D3.Move.hull
      simp only [hj,Bool.true_and,her hj]
      split <;> first | exact le_rfl | exact ha₂
    have eq : u.right.lo = r.lo := by omega
    refine ⟨eq,h.face_at ha hc hs hb (ini u.right.lo (by omega)) h₀.right h₁.right
      (mem_Icc.mpr ⟨le_rfl,ha₂⟩) ?_⟩
    rw [eq]; exact mem_Icc.mpr ⟨le_rfl,hc.inv.lohi _ h₁.right⟩
  have he' : Enabled g c.work (u.word.s,u.events) := by
    refine enabled_of_frontier hd ha.sound hz hf ?_ ?_
    · change l.hi = u.left.hi ∨ jLE u.events = false ∧ l.hi + g < u.result.lo
      by_cases hj : jLE u.events = true
      · exact .inl (left hj).1.symm
      have e : u.hull.1 = u.result.lo := by simp [D3.Move.hull,hj]
      exact leq.imp_right fun h => ⟨Bool.eq_false_iff.mpr hj,by omega⟩
    · change r.lo = u.right.lo ∨ jRE u.events = false ∧ u.result.hi + g < r.lo
      by_cases hj : jRE u.events = true
      · exact .inl (right hj).1.symm
      have e : u.hull.2 = u.result.hi := by simp [D3.Move.hull,hj]
      exact req.imp_right fun h => ⟨Bool.eq_false_iff.mpr hj,by omega⟩
  obtain ⟨z',hz',hkey⟩ := enabled_step hc.sound he'
  obtain ⟨_,el,ew,er,_⟩ := (by
    simpa only [Prod.mk.injEq] using Option.some.inj
      ((P21.Path.move_spec (branch_mem hz')).1.symm.trans hf) :
    z'.1.pre = pre ∧ z'.1.left = l ∧ z'.1.word = u.word ∧ z'.1.right = r ∧ z'.1.post = post)
  exact ⟨z',hz',ew.symm,(Prod.mk.inj hkey).2.symm,by rw [el]; exact left,by rw [er]; exact right⟩

end CritFPTAS.CA1V2J.P22.K.A22.Back
end


/-! Transport the three splice invariants through a matched pair of branches. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A22.Back
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words P21 P21.Path P3.Cut
open SC.Phi.N.lemmaB_inj_aux P7.Shuffle P16.altAgy.W2
open private P4.Has P4.region P4.Apart P4.contains_of_cover P4.compare_spans
  P4.Account P4.Account.inside P4.accounts P4.cover_spans P4.at_ob P4.Ob
  from CritFPTAS.CA1V2_P4
open private P21.Path.move_spec from CritFPTAS.CA1V2_P21_Path
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
variable {d m t g R : ℕ} {P : Finset ℕ} {L : Plan d} {p : Par} {x : Instc d}
  {w : Word d x.t} {bs cs : List (D4.Block d)}

open private P4.front P4.back P4.eaten P4.window P4.new_list P4.stays from CritFPTAS.CA1V2_P4

variable {a b c : CA2.Replay d t} {u u' : D3.Move d}

private theorem word_after (hd : 2 ≤ d) (ha : Good g P a) (hm : u ∈ D3.moves g a.work)
    (v : WWord d) : Item.wd v ∈ u.work ↔
    u.result = .wd v ∨ Item.wd v ∈ a.work ∧ v.s ∉ P4.region u.hull := by
  have he := P4.window (r := u) (focus_spec (P21.Path.move_spec hm).1).1
  have hh := swept_span hd ha.sound.1 ha.inv hm
  have ho (h : Item.wd v ∈ P4.front u ∨ Item.wd v ∈ P4.back u) :
      v.s ∉ P4.region u.hull := by
    have hs := P4.stays h (ha.sound.advance hm).inv
    have hv : v.s ≤ v.e := ha.inv.lohi (.wd v) (by rw [he]; simp only [List.mem_append]; tauto)
    have := hh.sub
    change v.e + g < u.result.lo ∨ u.result.hi + g < v.s at hs
    rw [mem_Icc]
    omega
  have hi (h : Item.wd v ∈ P4.eaten u) : v.s ∈ P4.region u.hull := by
    have hv : v.s ≤ v.e := ha.inv.lohi (.wd v) (by rw [he]; simp [h])
    exact mem_Icc.mpr ⟨(hh.within _ h).1,hv.trans (hh.within _ h).2⟩
  rw [he,P4.new_list]
  simp only [List.mem_append,List.mem_cons,eq_comm (a := Item.wd v)]
  tauto

private theorem att_after (hm : u ∈ D3.moves g a.work) {rs : List (SC.Phi.Rec d)}
    (he : attOf u.result = (if jLE u.events then attOf u.left else []) ++ rs ++
      (if jRE u.events then attOf u.right else [])) (r : SC.Phi.Rec d) :
    r ∈ attached u.work ↔ r ∈ attached a.work ∨ r ∈ rs := by
  have hw := P4.window (r := u) (focus_spec (P21.Path.move_spec hm).1).1
  rw [P4.new_list,hw]
  have eq (xs : List (Item d)) : attached xs = xs.flatMap attOf := by
    unfold attached
    congr 1
  simp only [eq,List.flatMap_append,List.flatMap_cons,he,List.mem_append,P4.eaten]
  split_ifs <;> simp only [List.flatMap_cons,List.flatMap_nil,List.mem_append,List.not_mem_nil,
    show attOf (.wd u.word) = [] from rfl] <;> tauto

def Formed (g : ℕ) (a : CA2.Replay d t) := ∃ U, a.walls = D2.spans g t U

theorem Formed.step (h : Formed g a) (u : D3.Move d) (i : ℕ) :
    Formed g (D3.advance g P a u i) := by
  change ∃ U, u.walls g t a.walls = D2.spans g t U
  unfold D3.Move.walls
  split
  · exact ⟨_,rfl⟩
  · exact h

private def sites (a : CA2.Replay d t) := a.walls.toFinset.biUnion fun u => Icc u.1 u.2

private theorem sites_iff {n : ℕ} : n ∈ sites a ↔ Paid a n := by
  simp [sites,Paid,P4.Has,P4.region]

private theorem Formed.closed (h : Formed g a) (n : ℕ) :
    n ∈ D2.closeSet g t (sites a) ↔ Paid a n := by
  obtain ⟨U,hu⟩ := h
  have hp (i) : i ∈ sites a ↔ i ∈ D2.closeSet g t U := by
    rw [sites_iff,Paid,hu,has_spans]
  rw [← sites_iff]
  simp only [D2.closeSet,mem_filter]
  constructor
  · rintro ⟨hn,i,hi,j,hj,hij⟩
    apply (hp n).mpr
    obtain ⟨_,l,hl,r,hr,h₁⟩ := mem_filter.mp ((hp i).mp hi)
    obtain ⟨_,y,hy,z,hz,h₂⟩ := mem_filter.mp ((hp j).mp hj)
    apply mem_filter.mpr
    refine ⟨hn,?_⟩
    by_cases hh : n ≤ r
    · exact ⟨l,hl,r,hr,by omega⟩
    by_cases hk : y ≤ n
    · exact ⟨y,hy,z,hz,by omega⟩
    exact ⟨r,hr,y,hy,by omega⟩
  intro hn
  exact ⟨(mem_filter.mp ((hp n).mp hn)).1,n,hn,n,hn,le_rfl,le_rfl,Nat.le_add_right ..⟩

private theorem paid_after {i : ℕ} (n : ℕ) :
    Paid (D3.advance g P a u i) n ↔
      if isOb u.result then n ∈ D2.closeSet g t (P4.region u.hull ∪ sites a) else Paid a n := by
  change P4.Has (u.walls g t a.walls) n ↔ _
  unfold D3.Move.walls
  split
  · simp only [has_spans,List.toFinset_cons,biUnion_insert,sites,P4.region]
  · rfl

theorem Joint.step (h : Joint a b c) (hd : 2 ≤ d) (ha : Good g P a) (hc : Good g P c) (hbg : Good g P b)
    (hs : Remote g bs cs) (haa : Covers bs a) (hb : Covers cs b) (hn : Formed g b)
    (hm : u ∈ D3.moves g a.work) (hm' : u' ∈ D3.moves g c.work)
    (hh : ∀ i ∈ P4.region u.hull, InBlocks bs i) (he : Aligned u u') (i j : ℕ) :
    Joint (D3.advance g P a u i) b (D3.advance g P c u' j) := by
  have hy := (P21.Path.move_spec hm').2.2
  rw [← he.word,← he.events] at hy
  obtain ⟨hf,hl,hr,rs,he₁,he₂⟩ := nw_update (P21.Path.move_spec hm).2.2 hy he.left he.right
  have eh : u.hull = u'.hull := by
    unfold D3.Move.hull
    rw [← he.events]
    exact Prod.ext hl hr
  refine ⟨?_,?_,?_⟩
  · intro v
    change Item.wd v ∈ u'.work ↔ Item.wd v ∈ u.work ∨ _
    rw [word_after hd hc hm',word_after hd ha hm,← eh,← face_eq,← face_eq,← hf,h.1]
    have hv (hvb : Item.wd v ∈ b.work) (hv : v.s ∈ P4.region u.hull) : False := by
      have := hs (hh _ hv) (hb.free _ hvb v.s (mem_Icc.mpr ⟨le_rfl,hbg.inv.lohi _ hvb⟩))
      omega
    tauto
  · intro n
    have eq : isOb u.result = isOb u'.result := by
      generalize u.result = x at hf ⊢
      generalize u'.result = y at hf ⊢
      cases x <;> cases y <;> first | rfl | simp [face,jw] at hf
    have ew : sites c = sites a ∪ sites b := by
      ext k
      rw [mem_union,sites_iff,sites_iff,sites_iff,h.2.1]
    rw [paid_after,paid_after,← eq,← eh,ew,← union_assoc]
    split
    · rw [split_close hs _ _ n,hn.closed]
      · exact fun k hk => (mem_union.mp hk).elim (hh k) (fun h => haa.paid k (sites_iff.mp h))
      · exact fun k hk => hb.paid k (sites_iff.mp hk)
    exact h.2.1 n
  · intro r
    change r ∈ attached u'.work ↔ r ∈ attached u.work ∨ _
    rw [he.events] at he₂
    rw [att_after hm' he₂,att_after hm he₁,h.2.2]
    tauto

end CritFPTAS.CA1V2J.P22.K.A22.Back
end


/-! Interleave two routes by the rightmost unfinished word. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A22.Back
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words P21 P21.Path P3.Cut
open SC.Phi.N.lemmaB_inj_aux P7.Shuffle P16.altAgy.W2
open private P4.Has P4.region P4.Apart P4.contains_of_cover P4.compare_spans
  P4.Account P4.Account.inside P4.accounts P4.cover_spans P4.at_ob P4.Ob
  from CritFPTAS.CA1V2_P4
open private P21.Path.move_spec from CritFPTAS.CA1V2_P21_Path
set_option maxHeartbeats 650000
set_option maxRecDepth 4096
variable {d m t g R : ℕ} {P : Finset ℕ} {L : Plan d} {p : Par} {x : Instc d}
  {w : Word d x.t} {bs cs : List (D4.Block d)}

variable {a b c : CA2.Replay d x.t} {q u : List (Path.Choice d)}

abbrev finishAt (L : Plan d) (x : Instc d) (w : Word d x.t)
    (a : CA2.Replay d x.t) (q : List (Path.Choice d)) :=
  perform L.block.g (permanents x.P w) a q

structure Track (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (bs : List (D4.Block d)) (a : CA2.Replay d x.t) (q : List (Path.Choice d)) : Prop where
  reach : Reachable L p x w a
  norm : Formed L.block.g a
  route : ∃ ys, Route L.block.g a.work q ys ∧ unfinishedAny ys = false
  covers : Covers bs (finishAt L x w a q)

variable {z : Path.Choice d}

theorem Track.head (h : Track L p x w bs a (z :: q)) :
    z ∈ (D3.moves L.block.g a.work).zipIdx ∧ Track L p x w bs (nextAt L x w a z) q := by
  obtain ⟨ys,ht,he⟩ := h.route
  cases ht with
  | cons hz hu =>
    exact ⟨hz,h.reach.step hz,h.norm.step _ _,⟨ys,hu,he⟩,h.covers⟩

theorem Track.start (h : Track L p x w bs a q) : Covers bs a := by
  induction q generalizing a with
  | nil => exact h.covers
  | cons z q ih => exact (h.reach.back h.head.1 (ih h.head.2)).1

theorem Track.no_step (h : Track L p x w bs a q)
    (hw : ∀ v, Item.wd v ∈ a.work → v.st.unfinished ≠ true) : q = [] := by
  cases q with
  | nil => rfl
  | cons z q =>
    have hf := h.reach.good.focused (P21.Path.move_spec (branch_mem h.head.1)).1
    exact (hw _ hf.word hf.unf).elim

def Interleave (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (bs cs : List (D4.Block d)) (a b c : CA2.Replay d x.t)
    (q u : List (Path.Choice d)) : Prop :=
  ∃ k ys, Route L.block.g c.work k ys ∧ Reachable L p x w (finishAt L x w c k) ∧
    Joint (finishAt L x w a q) (finishAt L x w b u) (finishAt L x w c k) ∧
    (∀ B ∈ bs, keys B q = keys B k) ∧ (∀ B ∈ cs, keys B u = keys B k)

theorem Interleave.swap (h : Interleave L p x w bs cs a b c q u) :
    Interleave L p x w cs bs b a c u q := by
  obtain ⟨k,ys,ht,hc,hj,hq,hu⟩ := h
  exact ⟨k,ys,ht,hc,hj.swap,hu,hq⟩

private def BoundWalk (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t) (n : ℕ) :=
  ∀ {bs cs a b c q u}, Track L p x w bs a q → Track L p x w cs b u →
    Reachable L p x w c → Remote L.block.g bs cs → Joint a b c → q.length + u.length < n →
    Interleave L p x w bs cs a b c q u

private theorem walk_head {n : ℕ} (ih : BoundWalk L p x w n)
    (ha : Track L p x w bs a q) (hb : Track L p x w cs b u)
    (hc : Reachable L p x w c) (hs : Remote L.block.g bs cs) (hj : Joint a b c)
    (hn : q.length + u.length ≤ n) {pre post : List (Item d)} {l r : Item d} {v : WWord d}
    (hf : focus c.work = some (pre,l,v,r,post)) (hv : Item.wd v ∈ a.work) :
    Interleave L p x w bs cs a b c q u := by
  have hf' := hc.good.focused hf
  cases q with
  | nil =>
    obtain ⟨ys,ht,he⟩ := ha.route
    cases ht
    have hu : unfinishedAny a.work = true := List.any_eq_true.mpr ⟨.wd v,hv,hf'.unf⟩
    exact (Bool.noConfusion (hu.symm.trans he))
  | cons z q =>
    obtain ⟨hz,ha'⟩ := ha.head
    have hz' := ha.reach.good.focused (P21.Path.move_spec (branch_mem hz)).1
    have eq : v = z.1.word := by
      rcases hz'.last v hv hf'.unf with he|he
      · exact he
      rcases hf'.last _ ((hj.1 _).mpr (.inl hz'.word)) hz'.unf with h|h
      · exact h.symm
      · omega
    subst v
    obtain ⟨hcov,hh⟩ := ha.reach.back hz ha'.start
    obtain ⟨y,hy,hal⟩ := hj.move hc.hd ha.reach.good hc.good hs hb.start hz hh hf
    have hstep : Joint (nextAt L x w a z) b (nextAt L x w c y) :=
      hj.step hc.hd ha.reach.good hc.good hb.reach.good hs hcov hb.start hb.norm
        (branch_mem hz) (branch_mem hy) hh hal z.2 y.2
    obtain ⟨k,ys,ht,hc',hj',hq,hu⟩ := ih ha' hb (hc.step hy) hs hstep (by simp at hn; omega)
    refine ⟨y :: k,ys,.cons hy ht,hc',hj',?_,?_⟩
    · intro B hB
      have he := hq B hB
      unfold keys at he ⊢
      simp only [List.filter_cons,hal.word]
      split <;> simp only [List.map_cons,hal.word,hal.events,he]
    · intro B hB
      have hit := (swept_span hc.hd hc.hg ha.reach.good.inv (branch_mem hz)).hit
      have h₁ := hh _ (mem_Icc.mpr hit)
      have out : D4.inside B.span y.1.word.s = false := by
        rw [← hal.word,D4.inside,decide_eq_false_iff_not]
        intro h
        have := hs h₁ (show InBlocks cs z.1.word.s from
          ⟨B.span,List.mem_map_of_mem hB,mem_Icc.mpr h⟩)
        omega
      rw [hu B hB]
      simp [keys,out]

theorem walk (ha : Track L p x w bs a q) (hb : Track L p x w cs b u)
    (hc : Reachable L p x w c) (hs : Remote L.block.g bs cs) (hj : Joint a b c) :
    Interleave L p x w bs cs a b c q u := by
  suffices h : ∀ n, BoundWalk L p x w n from h _ ha hb hc hs hj (Nat.lt_succ_self _)
  intro n
  induction n with
  | zero => intro bs cs a b c q u h₁ h₂ h₃ h₄ h₅ hn; omega
  | succ n ih =>
    intro bs cs a b c q u ha hb hc hs hj hn
    by_cases he : unfinishedAny c.work = true
    · obtain ⟨k,hk⟩ := hc.mem
      obtain ⟨pre,l,v,r,post,hf,_⟩ := P3.layer_focus p x L w hc.hr hc.hg hk he
      rcases (hj.1 v).mp (hc.good.focused hf).word with hv|hv
      · exact walk_head ih ha hb hc hs hj (by omega) hf hv
      · exact (walk_head ih hb ha hc hs.symm hj.swap (by omega) hf hv).swap
    have hk (v) (hv : Item.wd v ∈ c.work) (hu : v.st.unfinished = true) : False :=
      he (List.any_eq_true.mpr ⟨.wd v,hv,hu⟩)
    have eq := ha.no_step fun v hv => hk v ((hj.1 v).mpr (.inl hv))
    have eu := hb.no_step fun v hv => hk v ((hj.1 v).mpr (.inr hv))
    subst q u
    exact ⟨[],_,.nil _,hc,hj,fun _ _ => rfl,fun _ _ => rfl⟩

end CritFPTAS.CA1V2J.P22.K.A22.Back
end
