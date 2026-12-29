import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P7_Restriction

/-!
# P7. Recovering moves with different obstacle attachments

A restricted replay may see a strict sublist of the attachments on its
neighbouring obstacles. The stored endpoints recover all gap tests, and
only a free neighbour can contribute a state. Compare outputs after
forgetting the list of attachments, even when the obstacle is absorbed.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P7.Shuffle
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words D3 D4 P3 P3.Barrier
open SC.Phi.N SC.Phi.N.lemmaB_inj_aux
open private test find_unique focus_three core_gaps from CritFPTAS.CA1V2_P7_Frontier

set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
variable {d m t g R : ℕ} {a : Replay d t} {r : Move d}

section Events
variable {b b' c c' : Item d} {v : WWord d}

def face := jw (d := d) true

theorem face_eq {u : WWord d} : face b = some u ↔ b = .wd u := by
  cases b <;> simp [face,jw]

private theorem jw_eq (j : Bool) (h : j = true → face b = face b') :
    jw j b = jw j b' := by
  cases j
  · rfl
  · exact h rfl

private theorem jo_eq (j : Bool) (h : j = true → face b = face b') :
    jo j b = jo j b' := by
  cases j
  · rfl
  · cases b <;> cases b' <;> first | rfl | cases h rfl

private theorem attach_face (j k : Bool) (z : SC.Phi.Rec d)
    (h : (jo j b || jo k c) = true) : (attNew b z c j k).map face = some none := by
  cases j <;> cases k <;> cases b <;> cases c <;> first | rfl | cases h

private theorem cl_face {j k : Bool} {z : SC.Phi.Rec d} {mk : Bool} {xs : List (Side d)}
    (hl : j = true → face b = face b') (hr : k = true → face c = face c') :
    (clNew b z mk xs j k c).map face = (clNew b' z mk xs j k c').map face := by
  unfold clNew
  simp only [jw_eq j hl,jw_eq k hr,jo_eq j hl,jo_eq k hr]
  split
  · rfl
  split
  · rename_i h
    rw [attach_face _ _ _ h,attach_face _ _ _ (by rw [jo_eq j hl,jo_eq k hr]; exact h)]
  · rfl

private theorem pair_face (g : ℕ) (z : SC.Phi.Rec d) (xs : List (Side d))
    (u r : Option D2.Span) (es : List (Ev d)) (hl : b.hi = b'.hi) (hr : c.lo = c'.lo)
    (hL : jLE es = true → face b = face b') (hR : jRE es = true → face c = face c') :
    (nwPair g b v c z xs u r es).map face = (nwPair g b' v c' z xs u r es).map face := by
  have h₁ : gapB b (.wd v) = gapB b' (.wd v) := by rw [gapB,gapB,hl]
  have h₂ : gapB (.wd v) c = gapB (.wd v) c' := by rw [gapB,gapB,hr]
  rcases u with _ | ⟨p,i⟩ <;> rcases r with _ | ⟨q,j⟩ <;>
    rcases es with _ | ⟨e,_|⟨e',_|⟨e'',es⟩⟩⟩ <;>
    simp only [nwPair,← h₁,← h₂] <;> try rfl
  · cases he : decRun g q j (gapB (.wd v) c) .R e with
    | none => rfl
    | some o =>
      obtain ⟨h,_⟩ := decRun_R he
      simp only [Option.bind_some,pairNew]
      apply cl_face
      · simp [applyRun_j,isExh]
      · exact fun hj => hR (by simpa [jRE,h,applyRun_j] using hj)
  · cases he : decRun g p i (gapB b (.wd v)) .L e with
    | none => rfl
    | some o =>
      obtain ⟨h,_⟩ := decRun_L he
      simp only [Option.bind_some,pairNew]
      apply cl_face
      · exact fun hj => hL (by simpa [jLE,h,applyRun_j] using hj)
      · simp [applyRun_j,isExh]
  · cases he : decRun g p i (gapB b (.wd v)) .L e with
    | none => rfl
    | some o =>
      cases he' : decRun g q j (gapB (.wd v) c) .R e' with
      | none => rfl
      | some o' =>
        obtain ⟨h,h'⟩ := decRun_L he
        obtain ⟨k,k'⟩ := decRun_R he'
        simp only [Option.bind_some,pairNew]
        apply cl_face
        · exact fun hj => hL (by simpa [jLE,h,k',applyRun_j] using hj)
        · exact fun hj => hR (by simpa [jRE,k,h',applyRun_j] using hj)

private theorem new_face (g : ℕ) (es : List (Ev d)) (hl : b.hi = b'.hi) (hr : c.lo = c'.lo)
    (hL : jLE es = true → face b = face b') (hR : jRE es = true → face c = face c') :
    (nw g b v c es).map face = (nw g b' v c' es).map face := by
  unfold nw
  cases hb : brOf v es with
  | none => rfl
  | some B =>
    obtain ⟨he,hh⟩ := brOf_spec hb
    rw [he] at hL hR
    simp only [Option.bind_some]
    cases B with
    | fin => rfl
    | pair =>
      simp only [brPre] at hh
      simp only [brEvs,jLE_clean hh,jRE_clean hh] at hL hR
      exact pair_face _ _ _ _ _ _ hl hr hL hR
    | tp =>
      simp only [brPre] at hh
      simp only [brEvs,jRE_clean hh] at hR
      have h := hR (by simp [jRE,isJR])
      have hgap : gapB (.wd v) c = gapB (.wd v) c' := by rw [gapB,gapB,hr]
      rw [nwBr,nwBr,hgap]
      split
      · cases c <;> cases c' <;> simp [face,jw] at h <;> first | rfl | contradiction | rw [h]
      · rfl
    | tm =>
      simp only [brPre] at hh
      simp only [brEvs,jLE_clean hh] at hL
      have h := hL (by simp [jLE,isJL])
      have hgap : gapB b (.wd v) = gapB b' (.wd v) := by rw [gapB,gapB,hl]
      rw [nwBr,nwBr,hgap]
      split
      · cases b <;> cases b' <;> simp [face,jw] at h <;> first | rfl | contradiction | rw [h]
      · rfl
end Events

theorem local_move_face (hd : 2 ≤ d) (g i : ℕ) (P : Finset ℕ)
    {b : Move d} {work localWork pre post : List (Item d)} {l r l' r' : Item d}
    (hm : b ∈ moves g work) (hf : focus localWork = some (pre,l,b.word,r,post))
    (hl : D4.neighbour (D4.frontier (b.record g P i)) 0 l = l')
    (hr : D4.neighbour (D4.frontier (b.record g P i)) 3 r = r')
    (h₁ : b.left.hi = l'.hi) (h₂ : b.right.lo = r'.lo)
    (hL : jLE b.events = true → face b.left = face l')
    (hR : jRE b.events = true → face b.right = face r') :
    ∃ y, face b.result = face y ∧ D4.localMove g localWork (b.record g P i) =
      some {b with pre := pre,left := l',right := r',post := post,result := y} := by
  obtain ⟨hF,he,hy⟩ := P3.Coordinates.move_focus (l := ⟨work,fun _ _ => 0,[]⟩) hm
  have hmatch := new_face (v := b.word) g _ h₁ h₂ hL hR
  rw [hy,Option.map_some] at hmatch
  obtain ⟨y,hy',hface⟩ := Option.map_eq_some_iff.mp hmatch.symm
  refine ⟨y,hface.symm,?_⟩
  unfold D4.localMove
  rw [hf]
  let f := D4.frontier (b.record g P i)
  change ((moves g [D4.neighbour f 0 l,.wd b.word,D4.neighbour f 3 r]).find?
    (test g (b.record g P i))).bind (fun c => some {c with pre := pre,post := post}) = _
  rw [hl,hr]
  let b' := {b with pre := [],left := l',right := r',post := [],result := y}
  have h : (moves g [l',.wd b.word,r']).find? (test g (b.record g P i)) = some b' := by
    have hu := (focus_spec hF).2.1
    have hr' : r'.isUnf = false := by
      have h := (focus_spec hf).2.2 r (by simp)
      rw [← hr]
      cases r <;> exact h
    rw [core_gaps g h₁ h₂] at he
    have hfocus := focus_three b' hu hr'
    change focus [l',.wd b.word,r'] = some ([],l',b.word,r',[]) at hfocus
    rw [moves,hfocus]
    apply find_unique
    · exact List.mem_filterMap.mpr ⟨b.events,he,Option.map_eq_some_iff.mpr ⟨_,hy',rfl⟩⟩
    · unfold test
      rw [decide_eq_true_eq,record_events,record_frontier]
      have hgl : b'.gapL = b.gapL := by simp only [b',Move.gapL,gapB,h₁]
      have hgr : b'.gapR = b.gapR := by simp only [b',Move.gapR,gapB,h₂]
      have hq : b'.query g = b.query g := by
        funext t
        simp only [Move.query,hgl,hgr]
      have hext : b'.extreme g = b.extreme g := by
        simp only [b',Move.extreme,Move.orbit,h₁,h₂]
      refine ⟨rfl,rfl,hgl,hgr,hext,rfl,?_⟩
      rw [hq]
      rfl
    · intro c hc ht
      obtain ⟨es,_,hc⟩ := List.mem_filterMap.mp hc
      obtain ⟨y,hn,rfl⟩ := Option.map_eq_some_iff.mp hc
      unfold test at ht
      have hh : es.flatMap eventTape = D4.events (b.record g P i) :=
        (of_decide_eq_true ht).2.1
      rw [record_events] at hh
      have hs := events_injective hd hh
      subst es
      rw [hy',Option.some.injEq] at hn
      subst y
      rfl
  rw [h]
  rfl


open private P4.Has P4.region P4.loc P4.at_ob P4.Ob P4.cover_spans P4.accounts
  P4.Account P4.Account.inside P4.contains_of_cover P4.Apart P4.compare_spans
  P4.front P4.back P4.eaten P4.window P4.new_list
  from CritFPTAS.CA1V2_P4
open private grouped_transfer word_mem from CritFPTAS.CA1V2_P7_Shuffle

variable {bs : List (Block d)} {b : Block d} {P : Finset ℕ} {i : ℕ}
  {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}

structure Covers (bs : List (Block d)) (a : Replay d t) : Prop where
  free : ∀ v, Item.wd v ∈ a.work → ∀ i ∈ Icc v.s v.e, P4.Has (bs.map Block.span) i
  paid : ∀ i, P4.Has a.walls i → P4.Has (bs.map Block.span) i

theorem Allocation.covers_work {a : Replay d x.t} {l : Layer d}
    (h : Allocation L.block.g a l bs)
    (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (ha : a ∈ finals L p x (permanents x.P w))
    (hbs : bs ∈ D4.group L.block.g a a.work []) : Covers bs a := by
  change a ∈ layer L p x w (rounds L p x (permanents x.P w)) at ha
  have hc := P4.accounts hd p x L w hr hg ha
  have ht := Stretch.bounds_layer hr hg ha
  have htr : Transfer a a.work (bs.flatMap Block.work) :=
    grouped_transfer (by omega) (layer_valid p x L w hr hg ha).1 hc ht (List.Subset.refl _) hbs
  have step (y : Item d) (hy : y ∈ bs.flatMap Block.work) (i : ℕ)
      (hi : i ∈ Icc y.lo y.hi) : P4.Has (bs.map Block.span) i := by
    obtain ⟨b,hb,hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨hl,hr'⟩ := h.inside b hb y hy
    exact ⟨_,List.mem_map_of_mem hb,mem_Icc.mpr
      ⟨hl.trans (mem_Icc.mp hi).1,(mem_Icc.mp hi).2.trans hr'⟩⟩
  constructor
  · intro v hv i hi
    exact step (.wd v) (word_mem (htr.free.symm ▸ mem_words hv)) i hi
  · intro i hi
    obtain ⟨y,hy,hy'⟩ := htr.cover i hi (P4.Account.inside hc i hi)
    exact step y hy i (P4.at_ob.mp hy').2

/-- The paid part of a result contains every free input, even if an
outside joined obstacle extends past the block. -/
structure SweptSpan (r : Move d) : Prop where
  within : ∀ v, Item.wd v ∈ P4.eaten r → r.hull.1 ≤ v.s ∧ v.e ≤ r.hull.2
  sub : r.result.lo ≤ r.hull.1 ∧ r.hull.2 ≤ r.result.hi
  hit : r.hull.1 ≤ r.word.s ∧ r.word.s ≤ r.hull.2

theorem swept_span (hd : 2 ≤ d) (hg : 2 ≤ g) (hi : SC.Phi.Inv g a.work)
    (hr : r ∈ moves g a.work) : SweptSpan r := by
  let l : Layer d := ⟨a.work,fun _ _ => 0,[]⟩
  have hv : Coordinates.Valid {a.src with centered := ∅} l :=
    ⟨fun _ _ _ _ _ _ => rfl,by simp,by simp [l]⟩
  have hw := (focus_spec (Coordinates.move_focus (l := l) hr).1).1
  change a.work = _ at hw
  obtain ⟨hlo,hhi,hleft,hright⟩ := (Coordinates.result_move hd hg hi hv hr).1
  have hh := hi.gap
  rw [hw] at hh
  obtain ⟨hb,hc⟩ := gap_win hh
  have hv' : r.word.s ≤ r.word.e := hi.lohi (.wd r.word) (by rw [hw]; simp)
  have hl := hi.lohi r.left (by rw [hw]; simp)
  have hu := hi.lohi r.right (by rw [hw]; simp)
  have left : r.result.lo ≤ r.hull.1 ∧ r.hull.1 ≤ r.word.s := by
    simp only [Move.hull]
    split
    · rename_i h
      rw [hleft ((Bool.and_eq_true ..).mp h).1]
      exact ⟨hl,by omega⟩
    · exact ⟨le_rfl,hlo⟩
  have right : r.word.e ≤ r.hull.2 ∧ r.hull.2 ≤ r.result.hi := by
    simp only [Move.hull]
    split
    · rename_i h
      rw [hright ((Bool.and_eq_true ..).mp h).1]
      exact ⟨by omega,hu⟩
    · exact ⟨hhi,le_rfl⟩
  refine ⟨?_,⟨left.1,right.2⟩,left.2,hv'.trans right.1⟩
  intro v h
  simp only [P4.eaten,List.mem_append,List.mem_singleton,Item.wd.injEq] at h
  rcases h with (h|rfl)|h
  · split at h
    · rename_i hj
      have he := (List.mem_singleton.mp h).symm
      have hz : r.hull.1 = v.s := by simp [Move.hull,hleft hj,he,isOb]; rfl
      have hq : v.e = r.left.hi := by rw [he]; rfl
      exact ⟨hz.le,by omega⟩
    · contradiction
  · exact ⟨left.2,right.1⟩
  · split at h
    · rename_i hj
      have he := (List.mem_singleton.mp h).symm
      have hz : r.hull.2 = v.e := by simp [Move.hull,hright hj,he,isOb]; rfl
      have hq : v.s = r.right.lo := by rw [he]; rfl
      exact ⟨by omega,hz.symm.le⟩
    · contradiction

theorem Covers.preimage (hd : 2 ≤ d) (hg : 2 ≤ g) (hi : SC.Phi.Inv g a.work)
    (hacc : P4.Account R a)
    (ht : ∀ y ∈ a.work, y.hi ≤ t) (hn : ∀ y ∈ r.work, y.hi ≤ t)
    (hr : r ∈ moves g a.work) (h : Covers bs (advance g P a r i)) :
    Covers bs a ∧ ∀ k ∈ P4.region r.hull, P4.Has (bs.map Block.span) k := by
  have hh := swept_span hd hg hi hr
  have he : r.result ∈ r.work := by simp [Move.work,wrap]
  have whole (k : ℕ) (hk : k ∈ P4.region r.hull) : P4.Has (bs.map Block.span) k := by
    have hk' : k ∈ Icc r.result.lo r.result.hi := mem_Icc.mpr
      ⟨hh.sub.1.trans (mem_Icc.mp hk).1,(mem_Icc.mp hk).2.trans hh.sub.2⟩
    have hkt := (mem_Icc.mp hk').2.trans (hn _ he)
    cases hres : r.result with
    | wd v =>
      rw [hres] at hk' he
      exact h.free v he k hk'
    | ob =>
      apply h.paid
      change P4.Has (r.walls g t a.walls) k
      rw [Move.walls,if_pos (by simp [hres,isOb])]
      exact P4.cover_spans _ (mem_biUnion.mpr
        ⟨_,List.mem_toFinset.mpr List.mem_cons_self,hk⟩) hkt
  refine ⟨⟨?_,?_⟩,whole⟩
  · intro v hv k hk
    have hw := (focus_spec (Coordinates.move_focus (l := ⟨a.work,fun _ _ => 0,[]⟩) hr).1).1
    rw [P4.window (r := r) (ws := a.work) hw] at hv
    simp only [List.mem_append] at hv
    rcases hv with (hv|hv)|hv
    · exact h.free v (show .wd v ∈ r.work by rw [P4.new_list]; simp [hv]) k hk
    · obtain ⟨hl,hu⟩ := hh.within _ hv
      exact whole k (mem_Icc.mpr ⟨hl.trans (mem_Icc.mp hk).1,(mem_Icc.mp hk).2.trans hu⟩)
    · exact h.free v (show .wd v ∈ r.work by rw [P4.new_list]; simp [hv]) k hk
  · intro k hk
    obtain ⟨y,hy,hy'⟩ := P4.Account.inside hacc _ hk
    have hkt := (mem_Icc.mp (P4.at_ob.mp hy').2).2.trans (ht _ hy)
    apply h.paid
    change P4.Has (r.walls g t a.walls) k
    unfold Move.walls
    split
    · obtain ⟨z,hz,hz'⟩ := hk
      exact P4.cover_spans _ (mem_biUnion.mpr
        ⟨z,List.mem_toFinset.mpr (List.mem_cons_of_mem _ hz),hz'⟩) hkt
    · exact hk

theorem hull_inside (hg : 1 ≤ g) (hsep : (bs.map Block.span).Pairwise (P4.Apart g))
    (hb : b ∈ bs) (hh : SweptSpan r)
    (hc : ∀ k ∈ P4.region r.hull, P4.Has (bs.map Block.span) k)
    (hs : swept b r = true) : D4.enclosed b.span r.hull = true :=
  decide_eq_true (P4.contains_of_cover hg hsep (List.mem_map_of_mem hb)
    (mem_Icc.mpr (show b.span.1 ≤ r.word.s ∧ r.word.s ≤ b.span.2 from of_decide_eq_true hs))
    (mem_Icc.mpr hh.hit) hc)

def visible (b : Block d) (y : Item d) : Option (WWord d) :=
  if D4.inside b.span y.lo then face y else none

theorem visible_wd {v : WWord d} {y : Item d} :
    visible b y = some v ↔ y = .wd v ∧ D4.inside b.span v.s = true := by
  cases y with
  | ob => simp [visible,face,jw]
  | wd u =>
    simp only [visible,show (Item.wd u).lo = u.s from rfl,show face (.wd u) = some u from rfl]
    split <;> simp_all <;> grind

theorem visible_in {y : Item d}
    (h : ∀ v, y = .wd v → D4.enclosed b.span (v.s,v.e) = true ∧ v.s ≤ v.e) :
    visible b y = face y := by
  cases y with
  | ob => simp [visible,face,jw]
  | wd v =>
    obtain ⟨he,hv⟩ := h v rfl
    have hi : D4.inside b.span v.s = true := by
      simp only [D4.inside,D4.enclosed,decide_eq_true_eq] at he ⊢
      omega
    simp [visible,Item.lo,hi]

theorem neighbour_face (f : Tape) (k : ℕ) (y : Item d) :
    face (neighbour f k y) = face y := by cases y <;> rfl

theorem move_at_focus (hd : 2 ≤ d) (hg : 2 ≤ g) (P : Finset ℕ) (i : ℕ)
    {ys pre post : List (Item d)} {l u : Item d}
    (hi : SC.Phi.Inv g a.work) (hr : r ∈ moves g a.work)
    (hh : D4.enclosed b.span r.hull = true)
    (hf : focus ys = some (pre,l,r.word,u,post))
    (hl : visible b r.left = face l) (hu : visible b r.right = face u) :
    ∃ q, D4.localMove g ys (r.record g P i) = some q ∧ Corresponds b r q ∧
      q.pre = pre ∧ q.post = post ∧ face q.left = face l ∧ face q.right = face u ∧
      face r.result = face q.result := by
  let f := D4.frontier (r.record g P i)
  let l' := neighbour f 0 l
  let u' := neighbour f 3 u
  have h₁ : r.left.hi = l'.hi := by
    unfold l' f
    rw [record_frontier]
    cases l with
    | ob => rfl
    | wd v => rw [((visible_wd (v := v)).mp hl).1]; rfl
  have h₂ : r.right.lo = u'.lo := by
    unfold u' f
    rw [record_frontier]
    cases u with
    | ob => rfl
    | wd v => rw [((visible_wd (v := v)).mp hu).1]; rfl
  have hx := swept_span hd hg hi hr
  have hw := (focus_spec (Coordinates.move_focus (l := ⟨a.work,fun _ _ => 0,[]⟩) hr).1).1
  change a.work = _ at hw
  have kept (y : Item d) (hy : y ∈ P4.eaten r) :
      ∀ v, y = .wd v → D4.enclosed b.span (v.s,v.e) = true ∧ v.s ≤ v.e := by
    rintro v rfl
    obtain ⟨hle,hre⟩ := hx.within v hy
    have hm : .wd v ∈ a.work := by rw [P4.window (r := r) hw]; simp [hy]
    refine ⟨?_,hi.lohi _ hm⟩
    simp only [D4.enclosed,decide_eq_true_eq] at hh ⊢
    omega
  have hL : jLE r.events = true → face r.left = face l' := by
    intro h
    exact (visible_in (kept _ (by simp [P4.eaten,h]))).symm.trans
      (hl.trans (neighbour_face f 0 l).symm)
  have hR : jRE r.events = true → face r.right = face u' := by
    intro h
    exact (visible_in (kept _ (by simp [P4.eaten,h]))).symm.trans
      (hu.trans (neighbour_face f 3 u).symm)
  obtain ⟨y,hy,he⟩ := local_move_face hd g i P hr hf (l' := l') (r' := u') rfl rfl h₁ h₂ hL hR
  refine ⟨_,he,⟨rfl,rfl,?_,?_,(kept _ (by simp [P4.eaten]) _ rfl).1,?_,fun _ => hh⟩,
    rfl,rfl,neighbour_face f 0 l,neighbour_face f 3 u,hy⟩
  · intro hj
    refine ⟨fun v => ?_,fun v hv => (kept _ (by simp [P4.eaten,hj]) v hv).1⟩
    change r.left = .wd v ↔ l' = .wd v
    rw [← face_eq,← face_eq,hL hj]
  · intro hj
    refine ⟨fun v => ?_,fun v hv => (kept _ (by simp [P4.eaten,hj]) v hv).1⟩
    change r.right = .wd v ↔ u' = .wd v
    rw [← face_eq,← face_eq,hR hj]
  · intro v
    change r.result = .wd v ↔ y = .wd v
    rw [← face_eq,← face_eq,hy]

theorem visible_result (hg : 1 ≤ g) (hsep : (bs.map Block.span).Pairwise (P4.Apart g))
    (hb : b ∈ bs) (hh : SweptSpan r)
    (h : Covers bs (advance g P a r i)) :
    visible b r.result = if swept b r then face r.result else none := by
  have he : r.result ∈ r.work := by simp [Move.work,wrap]
  have hj := hh.sub.1.trans hh.hit.1
  have hk := hh.hit.2.trans hh.sub.2
  cases hy : r.result with
  | ob => simp [visible,face,jw]
  | wd v =>
    rw [hy] at he hj hk
    change v.s ≤ r.word.s at hj
    change r.word.s ≤ v.e at hk
    have hi : r.word.s ∈ P4.region (v.s,v.e) := mem_Icc.mpr ⟨hj,hk⟩
    have iff : D4.inside b.span v.s = true ↔ swept b r = true := by
      simp only [swept,D4.inside,decide_eq_true_eq]
      constructor
      · intro hs
        have := P4.contains_of_cover hg hsep (List.mem_map_of_mem hb) (mem_Icc.mpr hs)
          (show v.s ∈ P4.region (v.s,v.e) from mem_Icc.mpr ⟨le_rfl,hj.trans hk⟩) (h.free v he)
        exact ⟨hs.1.trans hj,hk.trans this.2⟩
      · intro hs
        have := P4.contains_of_cover hg hsep (List.mem_map_of_mem hb) (mem_Icc.mpr hs)
          hi (h.free v he)
        exact ⟨this.1,hj.trans hs.2⟩
    simp only [visible,Item.lo,iff]

theorem visible_skip (hg : 1 ≤ g) (hsep : (bs.map Block.span).Pairwise (P4.Apart g))
    (hb : b ∈ bs) (hh : SweptSpan r)
    (hc : ∀ k ∈ P4.region r.hull, P4.Has (bs.map Block.span) k)
    (hs : swept b r ≠ true) (hi : SC.Phi.Inv g a.work)
    (hr : r ∈ moves g a.work) : ∀ y ∈ P4.eaten r, visible b y = none := by
  intro y hy
  cases he : visible b y with
  | none => rfl
  | some v =>
    obtain ⟨rfl,hyes⟩ := visible_wd.mp he
    obtain ⟨hv,he'⟩ := hh.within v hy
    have hw := (focus_spec (Coordinates.move_focus (l := ⟨a.work,fun _ _ => 0,[]⟩) hr).1).1
    have hse : v.s ≤ v.e := hi.lohi (.wd v)
      (by rw [P4.window (r := r) (ws := a.work) hw]; simp [hy])
    have hs' : v.s ∈ P4.region b.span := mem_Icc.mpr (of_decide_eq_true hyes)
    have hm := P4.contains_of_cover hg hsep (List.mem_map_of_mem hb) hs'
      (show v.s ∈ P4.region r.hull from mem_Icc.mpr ⟨hv,hse.trans he'⟩) hc
    exact False.elim (hs (decide_eq_true ⟨hm.1.trans hh.hit.1,hh.hit.2.trans hm.2⟩))

theorem joined_barriers (hi : SC.Phi.Inv g a.work) (hr : r ∈ moves g a.work) :
    (jLE r.events = true → face r.left = none → face r.result = none) ∧
    (jRE r.events = true → face r.right = none → face r.result = none) := by
  obtain ⟨hp,_,hl,hu⟩ := Coordinates.move_info (l := ⟨a.work,fun _ _ => 0,[]⟩) hi hr
  have holds (y : Item d) (hx : y.lo ≤ y.hi) (hn : face y = none) : Holds y y.lo := by
    cases y with
    | wd => cases hn
    | ob => exact ⟨le_rfl,hx⟩
  have frozen {y : Item d} {j} (h : Holds y j) : face y = none := by
    cases y with
    | wd => contradiction
    | ob => rfl
  exact ⟨fun hj hn => frozen (hp.1 hj _ (holds _ hl hn)),
    fun hj hn => frozen (hp.2 hj _ (holds _ hu hn)).1⟩

/-! In the work list collapse a nonempty run of placeholders to a
single obstacle. This retains both adjacency and the sentinel tests. -/
namespace Sequence
variable {α : Type}
def push : Option α → List (Option α) → List (Option α)
  | none, none :: xs => none :: xs
  | a, xs => a :: xs

def pack (xs : List (Option α)) := xs.foldr push []

variable {xs ys xs' ys' : List (Option α)} {u : Option α} {v : α}

@[simp] theorem pack_nil : pack ([] : List (Option α)) = [] := rfl
@[simp] theorem pack_cons (x : Option α) (xs : List (Option α)) :
    pack (x :: xs) = push x (pack xs) := rfl

theorem mem_push (x : Option α) (xs : List (Option α)) :
    u ∈ push x xs ↔ u = x ∨ u ∈ xs := by
  rcases xs with _|⟨_|y,ys⟩ <;> cases x <;> simp [push]

@[simp] theorem mem_pack : u ∈ pack xs ↔ u ∈ xs := by
  induction xs <;> simp_all [mem_push]

theorem pack_head (x : Option α) (xs : List (Option α)) :
    (pack (x :: xs)).head? = some x := by
  rw [pack_cons]
  generalize pack xs = zs
  rcases zs with _|⟨_|y,ys⟩ <;> cases x <;> rfl

theorem push_last (x y : Option α) (xs : List (Option α))
    (h : xs.getLast? = some y) : (push x xs).getLast? = some y := by
  rcases xs with _|⟨_|u,ys⟩
  · cases h
  all_goals cases x <;> simpa [push] using h

theorem pack_last (xs : List (Option α)) (x : Option α) :
    (pack (xs ++ [x])).getLast? = some x := by
  induction xs with
  | nil => cases x <;> rfl
  | cons y ys ih => exact push_last y x _ ih

theorem right_congr (h : pack ys = pack ys') (xs : List (Option α)) :
    pack (xs ++ ys) = pack (xs ++ ys') := by simp only [pack,List.foldr_append] at h ⊢; rw [h]

theorem push_twice (xs : List (Option α)) : push none (push none xs) = push none xs := by
  rcases xs with _|⟨_|y,ys⟩ <;> rfl

private theorem push_pack (x : Option α) (xs ys : List (Option α)) :
    pack (push x xs ++ ys) = push x (pack (xs ++ ys)) := by
  rcases xs with _|⟨_|y,ys⟩ <;> cases x <;> first | rfl | exact (push_twice _).symm

theorem packed (xs ys : List (Option α)) :
    pack (pack xs ++ ys) = pack (xs ++ ys) := by
  induction xs <;> simp_all only [pack_cons,List.cons_append,push_pack,pack_nil]

theorem both (hl : pack xs = pack xs') (hr : pack ys = pack ys') :
    pack (xs ++ ys) = pack (xs' ++ ys') := by
  rw [← packed xs,hl,packed,right_congr hr]

theorem split_word (xs ys : List (Option α)) (v : α) :
    pack (xs ++ some v :: ys) = pack xs ++ some v :: pack ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append,pack_cons,ih,pack_cons]
    generalize pack xs = zs
    rcases zs with _|⟨_|y,ys⟩ <;> cases x <;> rfl

theorem last_split {l : List α} {v : α} (h : v ∈ l) :
    ∃ s t, l = s ++ v :: t ∧ v ∉ t := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    by_cases hv : v ∈ l
    · obtain ⟨s,t,he,ht⟩ := ih hv
      exact ⟨x :: s,t,by rw [he]; rfl,ht⟩
    · obtain rfl := (List.mem_cons.mp h).resolve_right hv
      exact ⟨[],_,rfl,hv⟩

theorem last_unique {l l' r r' : List α} {v : α}
    (he : l ++ v :: r = l' ++ v :: r') (hr : v ∉ r) (hr' : v ∉ r') :
    l = l' ∧ r = r' := by
  rcases List.append_eq_append_iff.mp he with ⟨_|⟨k,ks⟩,hl,hu⟩|⟨_|⟨k,ks⟩,hl,hu⟩
  · simp at hl hu; exact ⟨hl.symm,hu⟩
  · simp at hu; exact False.elim (hr (by rw [hu.2]; simp))
  · simp at hl hu; exact ⟨hl,hu.symm⟩
  · simp at hu; exact False.elim (hr' (by rw [hu.2]; simp))

/-- Join across a cut in the compressed work list. A joined obstacle
is absorbed only by another obstacle. -/
theorem join_left {o : Option α} {j : Bool}
    (h : pack (xs ++ [u]) = pack (xs' ++ [u]))
    (ho : j = true → u = none → o = none) :
    pack ((xs ++ if j then [] else [u]) ++ [o]) =
      pack ((xs' ++ if j then [] else [u]) ++ [o]) := by
  cases j
  · exact both h rfl
  · simp only [if_true,List.append_nil]
    cases u with
    | none => rw [ho rfl rfl]; exact h
    | some v =>
      rw [split_word,split_word] at h
      exact both (List.append_cancel_right h) rfl

theorem join_right {o : Option α} {j : Bool}
    (h : pack (u :: ys) = pack (u :: ys'))
    (ho : j = true → u = none → o = none) :
    pack (o :: ((if j then [] else [u]) ++ ys)) =
      pack (o :: ((if j then [] else [u]) ++ ys')) := by
  cases j
  · exact right_congr h [o]
  · simp only [if_true,List.nil_append]
    cases u with
    | none => rw [ho rfl rfl]; exact h
    | some v =>
      have hh : some v :: pack ys = some v :: pack ys' := h
      exact right_congr (List.cons.inj hh).2 [o]

theorem change_both {o : Option α} (hl : pack (xs ++ [o]) = pack (xs' ++ [o]))
    (hr : pack (o :: ys) = pack (o :: ys')) :
    pack (xs ++ o :: ys) = pack (xs' ++ o :: ys') := by
  refine (right_congr hr xs).trans ?_
  simpa only [List.append_assoc,List.singleton_append] using both hl (ys := ys') rfl

end Sequence

open Sequence
open private P3.Cut.focus_of from CritFPTAS.CA1V2_P3_Cuts

def Tracks (b : Block d) (xs ys : List (Item d)) :=
  pack (xs.map (visible b)) = pack (ys.map face)

variable {ys : List (Item d)}

theorem Tracks.focus (h : Tracks b a.work ys)
    (hr : r ∈ moves g a.work) (hs : swept b r = true) :
    ∃ pre l u post, SC.Phi.focus ys = some (pre,l,r.word,u,post) ∧
      visible b r.left = face l ∧ visible b r.right = face u ∧
      pack (r.pre.map (visible b) ++ [visible b r.left]) = pack (pre.map face ++ [face l]) ∧
      pack (visible b r.right :: r.post.map (visible b)) = pack (face u :: post.map face) := by
  obtain ⟨hw,hu,hf⟩ := focus_spec (Coordinates.move_focus (l := ⟨a.work,fun _ _ => 0,[]⟩) hr).1
  change a.work = _ at hw
  have hp : visible b (.wd r.word) = some r.word := visible_wd.mpr ⟨rfl,hs⟩
  have done (v : WWord d) (hv : some v ∈ pack ((r.right :: r.post).map (visible b))) :
      v.st.unfinished = false := by
    obtain ⟨y,hy,he⟩ := List.mem_map.mp (mem_pack.mp hv)
    rw [(visible_wd.mp he).1] at hy
    exact hf _ hy
  have he : pack (r.pre.map (visible b) ++ [visible b r.left]) ++
      some r.word :: pack ((r.right :: r.post).map (visible b)) = pack (ys.map face) := by
    unfold Tracks at h
    rw [← h,hw,List.map_append,List.map_cons,List.map_cons,List.map_cons,hp,← split_word]
    simp
  have hmem : some r.word ∈ ys.map face := mem_pack.mp (by rw [← he]; simp)
  obtain ⟨l,hl,he'⟩ := List.mem_map.mp hmem
  rw [face_eq] at he'
  subst l
  obtain ⟨pre,post,hys,hn⟩ := last_split hl
  rw [hys,List.map_append,List.map_cons,List.map_cons,show face (Item.wd r.word) = some r.word from rfl,
    split_word] at he
  obtain ⟨hle,hre⟩ := last_unique he (fun hd => Bool.false_ne_true ((done _ hd).symm.trans hu))
    (by simpa [List.mem_map,face_eq] using hn)
  have hrest : ∀ y ∈ post, y.isUnf = false := by
    intro y hy
    cases y with
    | ob => rfl
    | wd v =>
      exact done v (by rw [List.map_cons,hre,mem_pack]; exact List.mem_map.mpr ⟨_,hy,rfl⟩)
  rcases List.eq_nil_or_concat pre with hpre|⟨pre,l,hpre⟩
  · rw [hpre,List.map_nil,pack_nil] at hle
    have ht := mem_pack.mpr (show visible b r.left ∈ r.pre.map (visible b) ++ [visible b r.left]
      by simp)
    rw [hle] at ht
    contradiction
  subst hpre
  cases post with
  | nil =>
    have ht := mem_pack.mpr (show visible b r.right ∈ (r.right :: r.post).map (visible b)
      from List.mem_map.mpr ⟨_,List.mem_cons_self,rfl⟩)
    rw [List.map_cons,hre] at ht
    contradiction
  | cons u post =>
    rw [List.concat_eq_append] at hys hle
    rw [List.map_append,List.map_singleton] at hle
    rw [List.map_cons] at hre
    rw [List.append_assoc,List.singleton_append] at hys
    refine ⟨pre,l,u,post,by rw [hys]; exact P3.Cut.focus_of hu hrest,?_,?_,hle,hre⟩
    · have hp := congrArg List.getLast? hle
      rw [pack_last,pack_last] at hp
      exact Option.some.inj hp
    · have hp := congrArg List.head? hre
      rw [pack_head,pack_head] at hp
      exact Option.some.inj hp

theorem Tracks.skip (h : Tracks b a.work ys)
    (hr : r ∈ moves g a.work) (hv : ∀ y ∈ P4.eaten r, visible b y = none)
    (he : visible b r.result = none) : Tracks b r.work ys := by
  have hw := (focus_spec (Coordinates.move_focus (l := ⟨a.work,fun _ _ => 0,[]⟩) hr).1).1
  have hn : pack ((P4.eaten r).map (visible b)) = [none] := by
    have hj := hv (.wd r.word) (by simp [P4.eaten])
    have hl (hl : jLE r.events = true) := hv r.left (by simp [P4.eaten,hl])
    have hu (hu : jRE r.events = true) := hv r.right (by simp [P4.eaten,hu])
    cases h₁ : jLE r.events <;> cases h₂ : jRE r.events <;>
      simp [P4.eaten,h₁,h₂,hj,hl,hu,push]
  unfold Tracks at h ⊢
  rw [← h,P4.new_list,P4.window (r := r) (ws := a.work) hw,List.append_assoc,
    List.map_append,List.map_cons,he,List.map_append,List.map_append]
  apply right_congr
  exact both (xs := [none]) (show pack [none] = _ from hn.symm) rfl

theorem Tracks.take (h : Tracks b a.work ys) (hd : 2 ≤ d) (hg : 2 ≤ g)
    (P : Finset ℕ) (i : ℕ)
    (hi : SC.Phi.Inv g a.work) (hr : r ∈ moves g a.work)
    (hs : swept b r = true) (hh : D4.enclosed b.span r.hull = true)
    (he : visible b r.result = face r.result) :
    ∃ q, D4.localMove g ys (r.record g P i) = some q ∧ Corresponds b r q ∧
      Tracks b r.work q.work := by
  obtain ⟨pre,l,u,post,hf,hl,hu,hleft,hright⟩ := h.focus hr hs
  obtain ⟨q,hq,hm,hpre,hpost,h₁,h₂,hy⟩ :=
    move_at_focus hd hg P i hi hr hh hf hl hu
  refine ⟨q,hq,hm,?_⟩
  obtain ⟨g₁,g₂⟩ := joined_barriers hi hr
  have frozen (y z : Item d) (h : visible b y = face z)
      (heq : ∀ v, y = .wd v ↔ z = .wd v)
      (hn : visible b y = none) : face y = none := by
    cases y with
    | ob => rfl
    | wd v =>
      rw [h] at hn
      have hh := (heq v).mp rfl
      rw [hh] at hn
      cases hn
  rw [← hl] at hleft
  rw [← hu] at hright
  have hl' : jLE r.events = true → visible b r.left = none → face r.result = none :=
    fun hj hn => g₁ hj (frozen _ _ (hl.trans h₁.symm) (hm.left hj).1 hn)
  have hu' : jRE r.events = true → visible b r.right = none → face r.result = none :=
    fun hj hn => g₂ hj (frozen _ _ (hu.trans h₂.symm) (hm.right hj).1 hn)
  have hj := change_both (join_left hleft hl') (join_right hright hu')
  unfold Tracks
  rw [P4.new_list,P4.new_list]
  have hmapp (f : Item d → Option (WWord d)) (j : Bool) (x : Item d) :
      (if j then [] else [x]).map f = if j then [] else [f x] := by
    cases j <;> rfl
  simp only [P4.front,P4.back,List.map_append,List.map_cons,he,hpre,hpost,
    hm.same,hmapp,h₁,h₂,← hl,← hu,← hy]
  exact hj

/-- Restriction of the initial word list is sufficient for the whole
chronological replay. Old steps are never renumbered in this argument. -/
theorem follows_induction (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hsep : (bs.map Block.span).Pairwise (P4.Apart L.block.g)) (hb : b ∈ bs)
    (hinit : ∀ s ∈ D2.sources d x.t, let c := D2.beginReplay L.block.g p.R (permanents x.P w) s
      Covers bs c → Tracks b c.work
        (D2.beginReplay L.block.g p.R (blockers (restrictTo L.block.g p.R c b))
          (restrictSource s b.span)).work)
    {n : ℕ} {a : Replay d x.t} (ha : a ∈ layer L p x w n) (hc : Covers bs a) :
    ∃ ys, Follows L.block.g p.R (permanents x.P w) b a ys ∧ Tracks b a.work ys := by
  induction n generalizing a with
  | zero =>
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
    exact ⟨_,.first s hs,hinit s hs hc⟩
  | succ n ih =>
    have hn := Stretch.bounds_layer hr hg ha
    rw [layer_succ] at ha
    replace ha := List.mem_flatMap.mp ha
    obtain ⟨a,ha,ha'⟩ := ha
    unfold reduce at ha'
    split at ha'
    · obtain ⟨⟨r,i⟩,he,rfl⟩ := List.mem_map.mp ha'
      have hi := List.mem_zipIdx_iff_getElem?.mp he
      have hm : r ∈ moves L.block.g a.work := List.mem_of_getElem? hi
      have hv := (layer_valid p x L w hr hg ha).1
      have hh := swept_span (a := a) hd hg hv hm
      have ho := And.intro (hh.sub.1.trans hh.hit.1) (hh.hit.2.trans hh.sub.2)
      obtain ⟨hc',hu⟩ := Covers.preimage hd hg hv (P4.accounts hd p x L w hr hg ha)
        (Stretch.bounds_layer hr hg ha) hn hm hc
      obtain ⟨ys,hys,hy⟩ := ih ha hc'
      have hg' : 1 ≤ L.block.g := by omega
      have hr' := visible_result hg' hsep hb hh hc
      by_cases hs : swept b r = true
      · rw [if_pos hs] at hr'
        obtain ⟨q,hq,hc'',hy'⟩ := hy.take hd hg (insert 0 (insert x.t (permanents x.P w)))
          i hv hm hs (hull_inside hg' hsep hb hh hu hs) hr'
        exact ⟨q.work,.step hys hi ho hh.hit (by rw [if_pos hs]; exact ⟨q,hq,hc'',rfl⟩),hy'⟩
      · rw [if_neg hs] at hr'
        exact ⟨ys,.step hys hi ho hh.hit (by rw [if_neg hs]),
          hy.skip hm (visible_skip hg' hsep hb hh hu hs hv hm) hr'⟩
    · rw [List.mem_singleton.mp ha'] at hc ⊢
      exact ih ha hc
end CritFPTAS.CA1V2J.P7.Shuffle
