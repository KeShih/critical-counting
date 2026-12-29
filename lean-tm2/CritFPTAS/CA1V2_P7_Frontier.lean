import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_D4
import CritFPTAS.CA1V2_P3_Marks

/-!
# P7. Decoding the frontier after restriction

The branch number belongs to the full work list. A local replay uses
the event block, the two gap answers and all run queries. Decode
the variable-length side event before recovering the next tag
(CA1V2A-design.md:60, CA1V2_D3.lean:165–199).
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P7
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

theorem events_injective (hd : 2 ≤ d) :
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
theorem local_move (hd : 2 ≤ d) (g i : ℕ) (P : Finset ℕ) {b : Move d}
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

section Exterior
open SC.Phi.N

variable {b b' c c' : Item d} {v : WWord d}

private theorem core_gaps (g : ℕ) (hl : b.hi = b'.hi) (hr : c.lo = c'.lo) :
    coreEvs g b v c = coreEvs g b' v c' := by
  have hp (u z : Option D2.Span) : pairEvs g b v c u z = pairEvs g b' v c' u z := by
    cases u <;> cases z <;> simp only [pairEvs,oLs,oRs,gapB,hl,hr]
  have hs (p y) : sdEvs g b v c p y = sdEvs g b' v c' p y := by
    simp only [sdEvs,hp]
  have hc (p) : chainEvs g b v c p = chainEvs g b' v c' p := by
    simp only [chainEvs,hs,gapB,hl,hr]
    rfl
  simp only [coreEvs,hc,hp]

/-- The new item uses the state of a neighbour only when it is joined.
Lift the root independence argument (d6phiN_lemmaB_inj.lean:1282) to
option equality at fixed gaps. In particular no totality of an
unreachable placeholder work list is needed. -/
private theorem pair_gaps (g : ℕ) (z : SC.Phi.Rec d) (xs : List (Side d))
    (u r : Option D2.Span) (es : List (Ev d)) (hl : b.hi = b'.hi) (hr : c.lo = c'.lo)
    (hL : jLE es = true → b = b') (hR : jRE es = true → c = c') :
    nwPair g b v c z xs u r es = nwPair g b' v c' z xs u r es := by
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
      apply clNew_ind
      · simp [applyRun_j,isExh]
      · exact fun hj => hR (by simpa [jRE,h,applyRun_j] using hj)
  · cases he : decRun g p i (gapB b (.wd v)) .L e with
    | none => rfl
    | some o =>
      obtain ⟨h,_⟩ := decRun_L he
      simp only [Option.bind_some,pairNew]
      apply clNew_ind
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
        apply clNew_ind
        · exact fun hj => hL (by simpa [jLE,h,k',applyRun_j] using hj)
        · exact fun hj => hR (by simpa [jRE,k,h',applyRun_j] using hj)

private theorem new_gaps (g : ℕ) (es : List (Ev d)) (hl : b.hi = b'.hi) (hr : c.lo = c'.lo)
    (hL : jLE es = true → b = b') (hR : jRE es = true → c = c') :
    nw g b v c es = nw g b' v c' es := by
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
      exact pair_gaps _ _ _ _ _ _ hl hr hL hR
    | tp =>
      simp only [brPre] at hh
      simp only [brEvs,jRE_clean hh] at hR
      rw [hR (by simp [jRE,isJR])]
      rfl
    | tm =>
      simp only [brPre] at hh
      simp only [brEvs,jLE_clean hh] at hL
      rw [hL (by simp [jLE,isJL])]
      rfl
end Exterior

/-- The placeholders may even have the opposite obstacle flags. Their
inner endpoints must give the recorded gap, and an absorbed neighbour
must be supplied in full. -/
theorem local_move_exterior (hd : 2 ≤ d) (g i : ℕ) (P : Finset ℕ)
    {b : Move d} {work localWork pre post : List (Item d)} {l r l' r' : Item d}
    (hm : b ∈ moves g work) (hf : focus localWork = some (pre,l,b.word,r,post))
    (hl : D4.neighbour (D4.frontier (b.record g P i)) 0 l = l')
    (hr : D4.neighbour (D4.frontier (b.record g P i)) 3 r = r')
    (h₁ : b.left.hi = l'.hi) (h₂ : b.right.lo = r'.lo)
    (hL : jLE b.events = true → b.left = l') (hR : jRE b.events = true → b.right = r') :
    D4.localMove g localWork (b.record g P i) =
      some {b with pre := pre,left := l',right := r',post := post} := by
  unfold D4.localMove
  rw [hf]
  let f := D4.frontier (b.record g P i)
  change ((moves g [D4.neighbour f 0 l,.wd b.word,D4.neighbour f 3 r]).find?
    (test g (b.record g P i))).bind (fun c => some {c with pre := pre,post := post}) = _
  rw [hl,hr]
  let b' := {b with pre := [],left := l',right := r',post := []}
  have h : (moves g [l',.wd b.word,r']).find? (test g (b.record g P i)) = some b' := by
    obtain ⟨hF,he,hy⟩ := P3.Coordinates.move_focus (l := ⟨work,fun _ _ => 0,[]⟩) hm
    have hu := (focus_spec hF).2.1
    have hr' : r'.isUnf = false := by
      have h := (focus_spec hf).2.2 r (by simp)
      rw [← hr]
      cases r <;> exact h
    rw [core_gaps g h₁ h₂] at he
    rw [new_gaps g _ h₁ h₂ hL hR] at hy
    have hfocus := focus_three b' hu hr'
    change focus [l',.wd b.word,r'] = some ([],l',b.word,r',[]) at hfocus
    rw [moves,hfocus]
    apply find_unique
    · exact List.mem_filterMap.mpr ⟨b.events,he,Option.map_eq_some_iff.mpr ⟨_,hy,rfl⟩⟩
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
      rw [hy,Option.some.injEq] at hn
      subst y
      rfl
  rw [h]
  rfl

/-- Only joined neighbours enter a table. Both runs use the original
event word, so their contributions also agree after restriction. -/
theorem product_exterior {b : Move d} {l r : Item d} {L K : Layer d}
    (pre post : List (Item d)) (hw : L.free b.word = K.free b.word)
    (hl : jLE b.events = true → b.left = l ∧
      ∀ v, l = .wd v → L.free v = K.free v)
    (hr : jRE b.events = true → b.right = r ∧
      ∀ v, r = .wd v → L.free v = K.free v) :
    L.product b = K.product {b with pre := pre, left := l, right := r, post := post} := by
  have neighbor (a a' : Item d) (j : Bool)
      (h : j = true → a = a' ∧ ∀ v, a' = .wd v → L.free v = K.free v) :
      L.neighbor j a = K.neighbor j a' := by
    cases j with
    | false => rfl
    | true =>
      obtain ⟨rfl,he⟩ := h rfl
      cases a with
      | ob => rfl
      | wd v => simp only [Layer.neighbor,he v rfl]
  simp only [Layer.product,Move.runs,hw,neighbor _ _ _ hl,neighbor _ _ _ hr]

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

variable {m : ℕ} (Q : Quadrature d m)

theorem start_local (g R : ℕ) (P : Finset ℕ) (s : Source d t) (e : Draw d m t) :
    D4.localLayer Q g R e (D2.beginReplay g R P s) =
      some (D3.initial Q e (D2.beginReplay g R P s)) := by
  have he : D2.beginReplay g R (insert 0 (insert t P)) s = D2.beginReplay g R P s := by
    have : insert 0 (insert t (insert 0 (insert t P))) = insert 0 (insert t P) := by
      ext; simp
    simp only [D2.beginReplay,this]
  unfold D4.localLayer
  rw [blockers_start,show (D2.beginReplay g R P s).src = s from rfl,he]
  rfl

theorem advance_local (hd : 2 ≤ d) {R : ℕ} {P : Finset ℕ} {a : Replay d t} {l : Layer d}
    {e : Draw d m t} (b : Move d) (i : ℕ) (hl : D4.localLayer Q g R e a = some l)
    (hw : l.work = a.work) (hm : b ∈ moves g a.work) :
    D4.localLayer Q g R e (advance g P a b i) = some (l.applyMove b) := by
  have h := local_move_self hd g i (insert 0 (insert t P)) hm
  unfold D4.localLayer at hl ⊢
  simp only [advance,List.foldlM_append,List.foldlM_cons,List.foldlM_nil]
  unfold D4.blockers at hl ⊢
  simp only [hl]
  simp [hw,h]

/-- At every round the tape interpreter and the indexed replay give
the same whole layer. This includes all W7 signs and both runs in a
pair, before splitting the layer across final components. -/
theorem local_replay (hd : 2 ≤ d) (L : Plan d) (p : Par) (x : Instc d)
    (P : Finset ℕ) (e : Draw d m x.t) (a : Replay d x.t) (ha : a ∈ finals L p x P) :
    ∃ l, D4.localLayer Q L.block.g p.R e a = some l ∧
      replay Q L.block.g p.R P e a = some l ∧ l.work = a.work ∧
      D4.blockers a = insert 0 (insert x.t P) := by
  unfold finals at ha
  generalize rounds L p x P = n at ha
  induction n generalizing a with
  | zero =>
    rw [Function.iterate_zero_apply] at ha
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp ha
    exact ⟨_,start_local Q _ _ _ s e,rfl,rfl,blockers_start _ _ _ s⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply'] at ha
    obtain ⟨a,ha,h⟩ := List.mem_flatMap.mp ha
    obtain ⟨l,hl,hr,hw,hp⟩ := ih a ha
    unfold reduce at h
    split at h
    · obtain ⟨⟨b,i⟩,hi,rfl⟩ := List.mem_map.mp h
      have hi' := List.mem_zipIdx_iff_getElem?.mp hi
      refine ⟨l.applyMove b,advance_local Q hd b i hl hw (List.mem_of_getElem? hi'),
        advance_ok Q b i hr hw hi',?_,hp⟩
      unfold Layer.applyMove
      cases b.result <;> rfl
    · rw [List.mem_singleton] at h
      subst_vars
      exact ⟨_,hl,hr,hw,hp⟩

/-- Uniform replacement of the replay in a final valuation by the
decoder used by the split, prior to removing any step or frozen input. -/
theorem local_value (hd : 2 ≤ d) (L : Plan d) (p : Par) (x : Instc d)
    (w : Word d x.t) (ρ : Fin x.t → Fin m) {a : Replay d x.t}
    (ha : a ∈ finals L p x (permanents x.P w)) (σ : Finset x.V) :
    value Q L p x w ρ a σ =
      match D4.localLayer Q L.block.g p.R (draw w ρ) a with
      | none => 0
      | some l =>
        let v := D3.average x w a.src l σ
        ((if a.src.sign then -v else v : ℝ) : ℂ) := by
  obtain ⟨_,hl,hr,_⟩ := local_replay Q hd L p x _ (draw w ρ) a ha
  unfold value
  rw [hr,hl]

end CritFPTAS.CA1V2J.P7
