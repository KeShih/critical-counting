import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P22K_A1_I
import CritFPTAS.CA1V2_P7_Frontier
import CritFPTAS.CA1V2_P21_Replay

/-!
# P22K A1.1. Frontier independence of successful local replays

Use a common placeholder for obstacles when comparing the two work lists
(P22K-A1-plan.md:146–168). Each search still uses its own actual frontier.
By `nw_key`, a free result can only have joined free neighbours, so `nw_ind`
identifies the entire resulting word. This gives the step relation needed
by P21's comparison of free and frozen tables.
-/

namespace CritFPTAS.CA1V2J.P22.K.A1
open CA2 SC.Phi SC.Words SC.Phi.N.lemmaB_inj_aux D3
open P21.altAgy (StepRel layerEq_applyMove)
open private P3.Cut.focus_of from CritFPTAS.CA1V2_P3_Cuts

variable {d g : ℕ}

private def blank : Item d → Item d
  | .wd w => .wd w
  | .ob .. => .ob 0 0 []

private theorem same_word {a b : Item d} (h : blank a = blank b) (w : WWord d) :
    a = .wd w ↔ b = .wd w := by
  have hw (z : Item d) : blank z = .wd w ↔ z = .wd w := by cases z <;> simp [blank]
  rw [← hw, ← hw b, h]

private theorem focus_blank {xs pre post : List (Item d)} {l r : Item d} {w : WWord d}
    (hf : focus xs = some (pre,l,w,r,post)) :
    focus (xs.map blank) = some (pre.map blank,blank l,w,blank r,post.map blank) := by
  obtain ⟨he,hu,ht⟩ := focus_spec hf
  rw [he,List.map_append,List.map_cons,List.map_cons,List.map_cons]
  apply P3.Cut.focus_of hu
  intro z hz
  change z ∈ (r :: post).map blank at hz
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hz
  have h := ht y hy
  cases y <;> exact h

/-- The join flags detect every obstacle result (d6phiN_lemmaB_inj.lean:1508,1671). -/
private theorem result_blank {l l' r r' y y' : Item d} {w : WWord d} {es : List (Ev d)}
    (hl : blank l = blank l') (hr : blank r = blank r')
    (hy : nw g l w r es = some y) (hy' : nw g l' w r' es = some y') :
    blank y = blank y' := by
  have key := (nw_key hy).1.1
  cases ho : isOb y with
  | true =>
    have keep (x : Item d) : isOb (blank x) = isOb x := by cases x <;> rfl
    have ho' : isOb y' = true := by
      rw [(nw_key hy').1.1, ← keep l', ← hl, keep, ← keep r', ← hr, keep, ← key, ho]
    cases y <;> cases y' <;> first | rfl | contradiction
  | false =>
    have hj := Bool.or_eq_false_iff.mp (key.symm.trans ho)
    have joined {a b : Item d} {j : Bool} (h : blank a = blank b)
        (hj : (j && isOb a) = false) (he : j = true) : a = b := by
      cases a with
      | ob => simp [he,isOb] at hj
      | wd v => exact ((same_word h v).mp rfl).symm
    exact congrArg blank (nw_ind hy hy' (joined hl hj.1) (joined hr hj.2))

/-- Extract the focus, event tape and decoded result (CA1V2_D4.lean:135–144). -/
private theorem read_move {xs : List (Item d)} {s : Step} {m : Move d}
    (hm : D4.localMove g xs s = some m) :
    focus (xs.map blank) =
        some (m.pre.map blank,blank m.left,m.word,blank m.right,m.post.map blank) ∧
      m.events.flatMap eventTape = D4.events s ∧
      nw g m.left m.word m.right m.events = some m.result := by
  unfold D4.localMove at hm
  obtain ⟨⟨pre,l,w,r,post⟩,hf,hm⟩ := Option.bind_eq_some_iff.mp hm
  obtain ⟨b,hb,hb'⟩ := Option.bind_eq_some_iff.mp hm
  have htest := List.find?_some hb
  have ht : b.events.flatMap eventTape = D4.events s := (of_decide_eq_true htest).2.1
  have hmem := List.mem_of_find?_eq_some hb
  let L := D4.neighbour (D4.frontier s) 0 l
  let R := D4.neighbour (D4.frontier s) 3 r
  obtain ⟨_,hu,hr⟩ := focus_spec hf
  have h3 : focus [L,.wd w,R] = some ([],L,w,R,[]) := by
    apply P3.Cut.focus_of (pre := []) hu
    intro z hz
    obtain rfl := List.mem_singleton.mp hz
    have h := hr r List.mem_cons_self
    cases r <;> exact h
  rw [moves,h3] at hmem
  obtain ⟨es,_,he⟩ := List.mem_filterMap.mp hmem
  obtain ⟨y,hn,rfl⟩ := Option.map_eq_some_iff.mp he
  rw [← Option.some.inj hb']
  refine ⟨?_,ht,hn⟩
  have hnbr (i : ℕ) (x : Item d) : blank (D4.neighbour (D4.frontier s) i x) = blank x := by
    cases x <;> rfl
  change focus (xs.map blank) = some (pre.map blank,blank L,w,blank R,post.map blank)
  simpa only [L,R,hnbr] using focus_blank hf

private theorem compare_moves (hd : 2 ≤ d) {xs ys : List (Item d)} {s s' : Step}
    {a b : Move d} (hw : xs.map blank = ys.map blank) (hs : StepCore s s')
    (ha : D4.localMove g xs s = some a) (hb : D4.localMove g ys s' = some b) :
    a.work.map blank = b.work.map blank ∧ StepRel a b := by
  obtain ⟨fa,ea,na⟩ := read_move ha
  obtain ⟨fb,eb,nb⟩ := read_move hb
  rw [hw,fb] at fa
  simp only [Option.some.injEq,Prod.mk.injEq] at fa
  obtain ⟨hp,hl,hv,hr,hq⟩ := fa
  have he : b.events = a.events := P7.events_injective hd (eb.trans (hs.2.1.symm.trans ea.symm))
  rw [hv,he] at nb
  have hy := result_blank hl hr nb na
  refine ⟨?_,hv,he,fun _ v => (same_word hl v).symm,
    fun _ v => (same_word hr v).symm,fun v => (same_word hy v).symm⟩
  simp only [Move.work,wrap,he,List.map_append,apply_ite (List.map blank),
    List.map_cons,hp,hl,hr,hy,hq]

private theorem fold_agree (hd : 2 ≤ d) {xs ys : List Step} (hs : List.Forall₂ StepCore xs ys)
    {a b la lb : Layer d}
    (ha : xs.foldlM (fun l s => (D4.localMove g l.work s).map l.applyMove) a = some la)
    (hb : ys.foldlM (fun l s => (D4.localMove g l.work s).map l.applyMove) b = some lb)
    (hw : a.work.map blank = b.work.map blank) (hl : LayerAgree a b) :
    LayerAgree la lb := by
  induction hs generalizing a b with
  | nil =>
    rw [← Option.some.inj ha, ← Option.some.inj hb]
    exact hl
  | cons h _ ih =>
    rw [List.foldlM_cons] at ha hb
    obtain ⟨_,huMap,ha⟩ := Option.bind_eq_some_iff.mp ha
    obtain ⟨_,hvMap,hb⟩ := Option.bind_eq_some_iff.mp hb
    obtain ⟨u,hu,rfl⟩ := Option.map_eq_some_iff.mp huMap
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp hvMap
    obtain ⟨hw',hr⟩ := compare_moves hd hw h hu hv
    have work (l : Layer d) (m : Move d) : (l.applyMove m).work = m.work := by
      unfold Layer.applyMove
      cases m.result <;> rfl
    apply ih ha hb
    · rw [work,work,hw']
    · exact layerEq_applyMove (z₁ := (u,0)) (z₂ := (u,0)) hl rfl (StepRel.refl u) hr

/-- Frontier independence for two successful local replays (CA1V2_P22K_A1_I.lean:64). -/
theorem a1_1_proof_cx : A1_1 := by
  intro d m t hd Q g R _ e a b la lb h ha hb
  obtain ⟨hs,hf,hp,ht⟩ := h
  unfold D4.localLayer at ha hb
  rw [hs,hf,hp] at ha
  exact fold_agree hd ht ha hb rfl ⟨rfl,rfl⟩

end CritFPTAS.CA1V2J.P22.K.A1
