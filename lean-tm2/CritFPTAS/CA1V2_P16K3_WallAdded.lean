import CritFPTAS.CA1V2_P7_Matching

/-! The attachment created by one move on a wall. The left and right lists
    may contain arbitrary records, including records equal to the new one. -/
noncomputable section
namespace CritFPTAS.CA1V2J.P16.P16K3.ReqWall
open AH ReadoutAsm CA2 SC.Phi SC.Words D3 P3
open SC.Phi.N SC.Phi.N.lemmaB_inj_aux

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 4096

variable {d g : ℕ} {xs : List (Item d)} {r : Move d}

/-- The newly inserted list has length zero or one. Strip the left obstacle
    by its length, so identical records are handled positionally. -/
def addition (r : Move d) : List (SC.Phi.Rec d) :=
  ((attOf r.result).drop (if jLE r.events then attOf r.left else []).length).take 1

private def Fresh (l u : Item d) (j k : Bool) (a b : ℕ) (A : List (SC.Phi.Rec d)) : Prop :=
  ∃ z : SC.Phi.Rec d,
    A = (if j then attOf l else []) ++ z :: (if k then attOf u else []) ∧
    z.s = (if j && isOb l then l.hi + 1 else a) ∧
    z.e = (if k && isOb u then u.lo - 1 else b)

variable {l u : Item d} {j k : Bool} {a b : ℕ} {A : List (SC.Phi.Rec d)} {z : SC.Phi.Rec d}

private theorem fresh_attach (h : attNew l z u j k = some (.ob a b A)) :
    Fresh l u j k a b A := by
  apply Classical.byContradiction
  intro hnone
  cases j <;> cases l <;> cases k <;> cases u <;>
    simp only [attNew,Option.some.injEq,Item.ob.injEq,reduceCtorEq] at h
  all_goals
    obtain ⟨rfl,rfl,rfl⟩ := h
    simp [Fresh,attOf,isOb,Item.lo,Item.hi] at hnone

private theorem fresh_classify {mk : Bool} {ys : List (Side d)}
    (h : clNew l z mk ys j k u = some (.ob a b A)) :
    Fresh l u j k a b A := by
  unfold clNew at h
  split at h
  · contradiction
  dsimp only at h
  split at h
  · exact fresh_attach h
  obtain ⟨_,_,he⟩ := Option.map_eq_some_iff.mp h
  contradiction

private theorem fresh_pair {v : WWord d} {ys : List (Side d)} {ls rs : Option (ℕ × ℕ)}
    {es : List (Ev d)} (h : nwPair g l v u z ys ls rs es = some (.ob a b A)) :
    Fresh l u (jLE es) (jRE es) a b A := by
  have aux (o p : ROut d) (hp : pairNew l v u z ys o p = some (.ob a b A))
      (hj : jLE es = isExh o) (hk : jRE es = isExh p) :
      Fresh l u (jLE es) (jRE es) a b A := by
    rw [hj,hk]
    simp only [pairNew,applyRun_j] at hp
    exact fresh_classify hp
  unfold nwPair at h
  split at h
  · exact aux .none .none h rfl rfl
  · obtain ⟨o,ho,h⟩ := Option.bind_eq_some_iff.mp h
    exact aux o .none h (by simp [jLE,(decRun_L ho).1]) (by simp [jRE,(decRun_L ho).2,isExh])
  · obtain ⟨p,hp,h⟩ := Option.bind_eq_some_iff.mp h
    exact aux .none p h (by simp [jLE,(decRun_R hp).2,isExh]) (by simp [jRE,(decRun_R hp).1])
  · obtain ⟨o,ho,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p,hp,h⟩ := Option.bind_eq_some_iff.mp h
    exact aux o p h (by simp [jLE,(decRun_L ho).1,(decRun_R hp).2])
      (by simp [jRE,(decRun_L ho).2,(decRun_R hp).1])
  · contradiction

private theorem fresh_new {v : WWord d} {es : List (Ev d)}
    (h : nw g l v u es = some (.ob a b A)) :
    Fresh l u (jLE es) (jRE es) a b A := by
  obtain ⟨B,hB,ho⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨he,hc⟩ := brOf_spec hB
  cases B with
  | fin => simp [nwBr] at ho
  | pair =>
    simp only [brPre] at hc
    rw [he,brEvs,jLE_clean hc,jRE_clean hc]
    simp only [nwBr] at ho
    exact fresh_pair ho
  | tp =>
    simp only [brPre] at hc
    rw [he,brEvs,jLE_clean hc,jRE_clean hc]
    simp only [nwBr] at ho
    split at ho <;> try contradiction
    cases u with
    | wd x => cases hx : x.st <;> simp [tpNew,hx] at ho
    | ob =>
      simp only [tpNew,Option.some.injEq,Item.ob.injEq] at ho
      obtain ⟨rfl,rfl,rfl⟩ := ho
      exact ⟨_,rfl,rfl,rfl⟩
  | tm =>
    simp only [brPre] at hc
    rw [he,brEvs,jLE_clean hc,jRE_clean hc]
    simp only [nwBr] at ho
    split at ho <;> try contradiction
    cases l with
    | wd x => simp only [tmNew] at ho; split at ho <;> simp at ho
    | ob =>
      simp only [tmNew,Option.some.injEq,Item.ob.injEq] at ho
      obtain ⟨rfl,rfl,rfl⟩ := ho
      exact ⟨_,rfl,rfl,rfl⟩

theorem att_eq (_hd : 2 ≤ d) (_hg : 2 ≤ g) (_hx : SC.Phi.Inv g xs) (hr : r ∈ moves g xs) :
    attOf r.result = (if jLE r.events then attOf r.left else []) ++ addition r ++
      (if jRE r.events then attOf r.right else []) := by
  obtain ⟨_,_,h⟩ := Coordinates.move_focus (l := ⟨xs,fun _ _ => 0,[]⟩) hr
  cases hy : r.result with
  | wd v =>
    rw [hy] at h
    have hk := Bool.or_eq_false_iff.mp (nw_key h).1.1.symm
    have aux (y : Item d) (k : Bool) (hn : (k && isOb y) = false) :
        (if k then attOf y else []) = [] := by
      cases k <;> cases y <;> first | rfl | contradiction
    rw [aux _ _ hk.1,aux _ _ hk.2]
    simp [addition,hy,attOf]
  | ob =>
    rw [hy] at h
    obtain ⟨p,hp,_⟩ := fresh_new h
    have hnew : addition r = [p] := by
      rw [addition,hy,attOf,hp,List.drop_left]
      rfl
    rw [attOf,hp,hnew,List.append_assoc]
    rfl

theorem addition_bounds (hd : 2 ≤ d) (hg : 2 ≤ g) (hx : SC.Phi.Inv g xs)
    (hr : r ∈ moves g xs) (z : SC.Phi.Rec d) (hz : z ∈ addition r) :
    r.hull.1 ≤ z.s ∧ z.s ≤ z.e ∧ z.e ≤ r.hull.2 := by
  obtain ⟨hf,he,hy⟩ := Coordinates.move_focus (l := ⟨xs,fun _ _ => 0,[]⟩) hr
  obtain ⟨ha,hb,_⟩ := P3.Cut.edge hd hg hx hf he hy
  have hw : xs = r.pre ++ r.left :: Item.wd r.word :: r.right :: r.post := (focus_spec hf).1
  have hgap := hx.gap
  rw [hw] at hgap
  obtain ⟨hl,hu⟩ := gap_win hgap
  have hse : r.word.s ≤ r.word.e := hx.lohi (.wd r.word) (by rw [hw]; simp)
  cases hres : r.result with
  | wd => simp [addition,hres,attOf] at hz
  | ob a b A =>
    rw [hres] at hy ha hb
    obtain ⟨p,hp,hs,ht⟩ := fresh_new hy
    have hnew : addition r = [p] := by
      rw [addition,hres,attOf,hp,List.drop_left]
      rfl
    rw [hnew,List.mem_singleton] at hz
    subst z
    change a ≤ r.word.s at ha
    change r.word.e ≤ b at hb
    rw [Move.hull,hres]
    change (if jLE r.events && isOb r.left then r.left.hi else a) ≤ p.s ∧
      p.s ≤ p.e ∧ p.e ≤ (if jRE r.events && isOb r.right then r.right.lo else b)
    rw [hs,ht]
    split_ifs <;> omega


end CritFPTAS.CA1V2J.P16.P16K3.ReqWall
end
