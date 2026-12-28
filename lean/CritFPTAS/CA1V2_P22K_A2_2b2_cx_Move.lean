import CritFPTAS.CA1V2_P22K_A2_2b2_cx_Base

/-! The analogue of lemmaB_inj_aux.nw_ind for a shared obstacle.
Only its near endpoint enters the new attachment (SCPhiWords.lean:254). -/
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

open private P7.Shuffle.jw_eq P7.Shuffle.jo_eq from CritFPTAS.CA1V2_P7_Matching

def Matches (e : Item d → ℕ) (x y : Item d) := e x = e y ∧ face x = face y

def SameUpdate (j k : Bool) (l l' r r' y y' : Item d) :=
  face y = face y' ∧
  (if j && isOb l then l.hi else y.lo) = (if j && isOb l' then l'.hi else y'.lo) ∧
  (if k && isOb r then r.lo else y.hi) = (if k && isOb r' then r'.lo else y'.hi) ∧
  ∃ A : List (SC.Phi.Rec d),
    attOf y = (if j then attOf l else []) ++ A ++ (if k then attOf r else []) ∧
    attOf y' = (if j then attOf l' else []) ++ A ++ (if k then attOf r' else [])

variable {l l' r r' y y' : Item d} {j k : Bool}

private theorem word_update {v : WWord d}
    (h : jo j l = false) (h' : jo j l' = false)
    (f : jo k r = false) (f' : jo k r' = false) :
    SameUpdate j k l l' r r' (.wd v) (.wd v) := by
  have aux {j : Bool} {l : Item d} (h : jo j l = false) :
      (j && isOb l) = false ∧ (if j then attOf l else []) = [] := by
    cases j <;> cases l <;> first | exact ⟨rfl,rfl⟩ | contradiction
  refine ⟨rfl,?_,?_,[],?_,?_⟩
  · rw [(aux h).1,(aux h').1]; rfl
  · rw [(aux f).1,(aux f').1]; rfl
  · rw [(aux h).2,(aux f).2]; rfl
  · rw [(aux h').2,(aux f').2]; rfl

private inductive Side (e : Item d → ℕ) : Bool → Item d → Item d → Prop
  | skip (x x') : Side e false x x'
  | wd (v) : Side e true (.wd v) (.wd v)
  | ob (a b c f A B) : e (.ob a b A) = e (.ob c f B) → Side e true (.ob a b A) (.ob c f B)

private theorem side {e : Item d → ℕ} (h : j = true → Matches e l l') : Side e j l l' := by
  cases j
  · exact .skip _ _
  obtain ⟨he,hf⟩ := h rfl
  cases l <;> cases l'
  · exact .ob _ _ _ _ _ _ he
  · contradiction
  · contradiction
  · simp [face,jw] at hf
    subst hf
    exact .wd _

private theorem att_update {z : SC.Phi.Rec d}
    (h : attNew l z r j k = some y) (h' : attNew l' z r' j k = some y')
    (hl : j = true → Matches Item.hi l l') (hr : k = true → Matches Item.lo r r') :
    SameUpdate j k l l' r r' y y' := by
  cases side hl <;> cases side hr <;>
    simp only [Item.hi,Item.lo,attNew,Option.some.injEq,reduceCtorEq] at * <;>
    try contradiction
  all_goals subst_vars
  all_goals simp [SameUpdate,face,jw,attOf,isOb,Item.lo,Item.hi]
  all_goals exact ⟨[_],rfl,rfl⟩

private theorem cl_update {z : SC.Phi.Rec d} {mk : Bool} {xs : List (SC.Phi.Side d)}
    (h : clNew l z mk xs j k r = some y) (h' : clNew l' z mk xs j k r' = some y')
    (hl : j = true → Matches Item.hi l l') (hr : k = true → Matches Item.lo r r') :
    SameUpdate j k l l' r r' y y' := by
  have el := P7.Shuffle.jo_eq j (fun hj => (hl hj).2)
  have er := P7.Shuffle.jo_eq k (fun hk => (hr hk).2)
  unfold clNew at h h'
  simp only [P7.Shuffle.jw_eq j (fun hj => (hl hj).2),
    P7.Shuffle.jw_eq k (fun hk => (hr hk).2),el,er] at h
  split at h
  · contradiction
  rename_i he
  rw [if_neg he] at h'
  dsimp only at h h'
  split at h
  · rename_i ho
    rw [if_pos ho] at h'
    exact att_update h h' hl hr
  · rename_i ho
    rw [if_neg ho] at h'
    have heq := Option.some.inj (h.symm.trans h')
    subst y'
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp h
    simp at ho
    exact word_update (el.trans ho.1) ho.1 (er.trans ho.2) ho.2

private theorem pair_update {g : ℕ} {L L' : Item d} {w : WWord d} {R R' : Item d} {r : Rec d}
    {sides : List (SC.Phi.Side d)} {rl rr : Option (ℕ × ℕ)} {E : List (Ev d)} {X X' : Item d}
    (h : nwPair g L w R r sides rl rr E = some X) (h' : nwPair g L' w R' r sides rl rr E = some X')
    (hL : jLE E = true → Matches Item.hi L L') (hR : jRE E = true → Matches Item.lo R R') : SameUpdate (jLE E) (jRE E) L L' R R' X X' := by
  rcases rl with _ | ⟨p, b⟩ <;> rcases rr with _ | ⟨q, b'⟩ <;>
    rcases E with _ | ⟨e, _ | ⟨e', _ | ⟨e'', E⟩⟩⟩ <;> simp only [nwPair] at h h' <;>
    (try simp at h)
  · simp only [pairNew,applyRun_j] at h h'
    simpa only [jLE,jRE,List.any_nil,applyRun_j,isExh] using
      (cl_update h h' (by simp [isExh]) (by simp [isExh]))
  · cases hd : decRun g q b' (gapB (Item.wd w) R) Dir.R e with
    | none => simp [hd] at h
    | some oR =>
      cases hd' : decRun g q b' (gapB (Item.wd w) R') Dir.R e with
      | none => simp [hd'] at h'
      | some oR' =>
        have := decRun_val hd hd'; subst this
        simp only [hd, hd', Option.bind_some, pairNew,applyRun_j] at h h'
        obtain ⟨h1, h2⟩ := decRun_R hd
        simp only [jLE,jRE,List.any_cons,List.any_nil,Bool.or_false,h1,h2] at hL hR ⊢
        exact cl_update h h' hL hR
  · cases hd : decRun g p b (gapB L (Item.wd w)) Dir.L e with
    | none => simp [hd] at h
    | some oL =>
      cases hd' : decRun g p b (gapB L' (Item.wd w)) Dir.L e with
      | none => simp [hd'] at h'
      | some oL' =>
        have := decRun_val hd hd'; subst this
        simp only [hd, hd', Option.bind_some, pairNew,applyRun_j] at h h'
        obtain ⟨h1, h2⟩ := decRun_L hd
        simp only [jLE,jRE,List.any_cons,List.any_nil,Bool.or_false,h1,h2] at hL hR ⊢
        exact cl_update h h' hL hR
  · cases hd : decRun g p b (gapB L (Item.wd w)) Dir.L e with
    | none => simp [hd] at h
    | some oL =>
    cases hd2 : decRun g q b' (gapB (Item.wd w) R) Dir.R e' with
    | none => simp [hd, hd2] at h
    | some oR =>
    cases hd' : decRun g p b (gapB L' (Item.wd w)) Dir.L e with
    | none => simp [hd'] at h'
    | some oL' =>
    cases hd2' : decRun g q b' (gapB (Item.wd w) R') Dir.R e' with
    | none => simp [hd', hd2'] at h'
    | some oR' =>
      have := decRun_val hd hd'; subst this
      have := decRun_val hd2 hd2'; subst this
      simp only [hd, hd', hd2, hd2', Option.bind_some, pairNew,applyRun_j] at h h'
      obtain ⟨h1, h2⟩ := decRun_L hd
      obtain ⟨h1', h2'⟩ := decRun_R hd2
      simp only [jLE,jRE,List.any_cons,List.any_nil,Bool.or_false,h1,h2,h1',h2',Bool.false_or] at hL hR ⊢
      exact cl_update h h' hL hR

theorem nw_update {v : WWord d} {es : List (Ev d)}
    (h : nw g l v r es = some y) (h' : nw g l' v r' es = some y')
    (hl : jLE es = true → Matches Item.hi l l')
    (hr : jRE es = true → Matches Item.lo r r') :
    SameUpdate (jLE es) (jRE es) l l' r r' y y' := by
  unfold nw at h h'
  cases he : brOf v es with
  | none => simp [he] at h
  | some B =>
    obtain ⟨he',hc⟩ := brOf_spec he
    subst es
    simp only [he,Option.bind_some] at h h'
    cases B with
    | fin =>
      simp only [nwBr,Option.some.injEq] at h h'
      subst y y'
      simp only [brPre] at hc
      have a := jLE_of_clean hc
      have b := jRE_of_clean hc
      simp only [brEvs,a,b]
      exact word_update rfl rfl rfl rfl
    | pair =>
      simp only [brPre] at hc
      simp only [brEvs,jLE_clean hc,jRE_clean hc] at hl hr ⊢
      exact pair_update h h' hl hr
    | tp =>
      simp only [brPre] at hc
      simp only [brEvs,jRE_clean hc,jLE_clean hc] at hl hr ⊢
      simp [jLE,jRE,isJL,isJR] at hl hr ⊢
      simp only [nwBr] at h h'
      split at h <;> try contradiction
      split at h' <;> try contradiction
      cases side (j := true) (fun _ => hr) with
      | wd =>
        have heq := Option.some.inj (h.symm.trans h')
        subst y'
        refine ⟨rfl,rfl,rfl,attOf y,?_,?_⟩ <;> simp [attOf]
      | ob =>
        simp only [tpNew,Option.some.injEq] at h h'
        subst_vars
        simp_all [SameUpdate,face,jw,attOf,isOb,Item.lo]
        exact ⟨[_],rfl,rfl⟩
    | tm =>
      simp only [brPre] at hc
      simp only [brEvs,jRE_clean hc,jLE_clean hc] at hl hr ⊢
      simp [jLE,jRE,isJL,isJR] at hl hr ⊢
      simp only [nwBr] at h h'
      split at h <;> try contradiction
      split at h' <;> try contradiction
      cases side (j := true) (fun _ => hl) with
      | wd =>
        have heq := Option.some.inj (h.symm.trans h')
        subst y'
        refine ⟨rfl,rfl,rfl,attOf y,?_,?_⟩ <;> simp [attOf]
      | ob =>
        simp only [tmNew,Option.some.injEq] at h h'
        subst_vars
        simp_all [SameUpdate,face,jw,attOf,isOb,Item.hi]

end CritFPTAS.CA1V2J.P22.K.A22.Back
end
