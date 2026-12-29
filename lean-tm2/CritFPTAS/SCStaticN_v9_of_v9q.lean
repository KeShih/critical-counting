import CritFPTAS.SCStaticDefs

/-!
# SC-STATIC node [RESTRICT] (`v9_of_v9q`): drop `Fintype.card V ≤ n` from `V9Hypq`

Source: `proof/algorithm.md:7`, `formalization/reports/RQ1-design.md` §2.2.
Restricts a `DirectedProblem V d` to `{v : V // v ∈ P.S}`, preserving `run`, `bareRun`, `zw`,
`Aw`, `cycleSum`, `dampStep`, `DampSandwich`, `gibbsMarg`, `vertexCost`, and `biasCharge`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace CritFPTAS
namespace SCStatic
namespace N

open Finset

section Restrict

variable {V : Type} [Fintype V] [DecidableEq V] {d : ℕ} (P : DirectedProblem V d)

private abbrev SubV := {v : V // v ∈ P.S}

private def subEmb : SubV P ↪ V := Function.Embedding.subtype (· ∈ P.S)

private lemma univ_map_subEmb : (Finset.univ : Finset (SubV P)).map (subEmb P) = P.S := by
  ext x
  simp [subEmb]

private lemma card_subV : Fintype.card (SubV P) = P.S.card := Fintype.card_coe P.S

private def restrictSlots (v : SubV P) (p : Option (SubV P)) (j : Fin d) : Option (SubV P) :=
  match P.slots v.1 (p.map Subtype.val) j with
  | none => none
  | some u => if h : u ∈ P.S then some ⟨u, h⟩ else none

private lemma restrictSlots_eq_some {v u : SubV P} {p : Option (SubV P)} {j : Fin d} :
    restrictSlots P v p j = some u ↔ P.slots v.1 (p.map Subtype.val) j = some u.1 := by
  unfold restrictSlots
  cases hs : P.slots v.1 (p.map Subtype.val) j with
  | none => simp
  | some w =>
    by_cases hw : w ∈ P.S
    · simp only [dif_pos hw, Option.some.injEq]
      exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
    · simp only [dif_neg hw, reduceCtorEq, false_iff]
      intro h
      exact hw (Option.some.inj h ▸ u.2)

private def restrictProblem : DirectedProblem (SubV P) d where
  G := P.G.comap (subEmb P)
  decAdj := fun u v => P.decAdj u.1 v.1
  S := Finset.univ
  root := ⟨P.root, P.root_mem⟩
  root_mem := Finset.mem_univ _
  slots := restrictSlots P
  slot_adj := fun v p j u hu => by
    have h := P.slot_adj v.1 (p.map Subtype.val) j u.1 ((restrictSlots_eq_some P).1 hu)
    refine ⟨h.1, fun hp => h.2 ?_⟩
    simp [hp]
  slot_inj := fun v p j k u hj hk =>
    P.slot_inj v.1 (p.map Subtype.val) j k u.1
      ((restrictSlots_eq_some P).1 hj) ((restrictSlots_eq_some P).1 hk)
  slot_cover := fun v p u _ hadj hne hroot hpred => by
    have hne' : p.map Subtype.val ≠ some u.1 := by
      cases p with
      | none => simp
      | some x =>
        intro h
        apply hne
        exact congrArg some (Subtype.ext (Option.some.inj h))
    have hroot' : p.map Subtype.val = none → v.1 = P.root := by
      cases p with
      | none => intro _; exact congrArg Subtype.val (hroot rfl)
      | some x => intro h; cases h
    have hpred' : ∀ x, p.map Subtype.val = some x → P.G.Adj v.1 x := by
      intro x hx
      cases p with
      | none => cases hx
      | some y =>
        have hxy : y.1 = x := Option.some.inj hx
        exact hxy ▸ hpred y rfl
    obtain ⟨j, hj⟩ := P.slot_cover v.1 (p.map Subtype.val) u.1 u.2 hadj hne' hroot' hpred'
    exact ⟨j, (restrictSlots_eq_some P).2 hj⟩

private def mapWalkState (st : WalkState (SubV P)) : WalkState V :=
  ⟨st.R.map (subEmb P), st.cur.1, st.pred.map Subtype.val⟩

private def mapBareState (bs : BareState (SubV P)) : BareState V :=
  ⟨bs.visited.map (subEmb P), bs.cur.1, bs.pred.map Subtype.val⟩

private lemma restrict_step (st : WalkState (SubV P)) (ℓ : Letter d) :
    P.step (mapWalkState P st) ℓ = ((restrictProblem P).step st ℓ).map (mapWalkState P) := by
  unfold DirectedProblem.step
  have hslots : (restrictProblem P).slots st.cur st.pred (ℓ.1 ℓ.2) =
      restrictSlots P st.cur st.pred (ℓ.1 ℓ.2) := rfl
  have hcur : (mapWalkState P st).cur = st.cur.1 := rfl
  have hpred : (mapWalkState P st).pred = st.pred.map Subtype.val := rfl
  rw [hslots, hcur, hpred]
  cases hs : P.slots st.cur.1 (st.pred.map Subtype.val) (ℓ.1 ℓ.2) with
  | none =>
    have hsr : restrictSlots P st.cur st.pred (ℓ.1 ℓ.2) = none := by
      unfold restrictSlots; rw [hs]
    rw [hsr]; rfl
  | some u =>
    by_cases huS : u ∈ P.S
    · have hsr : restrictSlots P st.cur st.pred (ℓ.1 ℓ.2) = some ⟨u, huS⟩ := by
        unfold restrictSlots; rw [hs]; simp [huS]
      rw [hsr]
      dsimp only
      have hmem : u ∈ (mapWalkState P st).R ↔ ⟨u, huS⟩ ∈ st.R := by
        simp only [mapWalkState, mem_map, subEmb, Function.Embedding.subtype_apply]
        exact ⟨fun ⟨⟨_, _⟩, haR, ha⟩ => by subst ha; exact haR, fun h => ⟨⟨u, huS⟩, h, rfl⟩⟩
      by_cases hR : ⟨u, huS⟩ ∈ st.R
      · rw [if_pos (hmem.2 hR), if_pos hR]
        simp only [Option.map_some, Option.some.injEq, mapWalkState]
        congr 1
        ext x
        simp only [mem_sdiff, mem_erase, mem_map, subEmb, Function.Embedding.subtype_apply,
          DirectedProblem.mem_earlier]
        constructor
        · rintro ⟨⟨hne, ⟨a, haR, rfl⟩⟩, hnot⟩
          refine ⟨a, ⟨⟨fun h => hne (congrArg Subtype.val h), haR⟩, ?_⟩, rfl⟩
          rintro ⟨j, hj, hslot⟩
          exact hnot ⟨j, hj, (restrictSlots_eq_some P).1 hslot⟩
        · rintro ⟨a, ⟨⟨hne, haR⟩, hnot⟩, rfl⟩
          refine ⟨⟨fun h => hne (Subtype.ext h), ⟨a, haR, rfl⟩⟩, ?_⟩
          rintro ⟨j, hj, hslot⟩
          exact hnot ⟨j, hj, (restrictSlots_eq_some P).2 hslot⟩
      · rw [if_neg (mt hmem.1 hR), if_neg hR]
        rfl
    · have hsr : restrictSlots P st.cur st.pred (ℓ.1 ℓ.2) = none := by
        unfold restrictSlots; rw [hs]; simp [huS]
      have huR : u ∉ (mapWalkState P st).R := by
        simp only [mapWalkState, mem_map, subEmb, Function.Embedding.subtype_apply,
          not_exists, not_and]
        intro a _ ha
        exact huS (ha ▸ a.2)
      rw [hsr]
      dsimp only
      rw [if_neg huR]
      rfl

private lemma restrict_run : ∀ {t : ℕ} (w : Word d t),
    P.run w = ((restrictProblem P).run w).map (mapWalkState P)
  | 0, _ => by
    simp only [DirectedProblem.run, Option.map_some, mapWalkState,
      restrictProblem, univ_map_subEmb, Option.map_none]
  | t + 1, w => by
    change (P.run (Fin.tail w)).bind (fun st => P.step st (w 0)) =
      (((restrictProblem P).run (Fin.tail w)).bind
        (fun st => (restrictProblem P).step st (w 0))).map (mapWalkState P)
    rw [restrict_run (Fin.tail w)]
    cases h : (restrictProblem P).run (Fin.tail w) with
    | none => rfl
    | some st => exact restrict_step P st (w 0)

private lemma restrict_live {t : ℕ} (w : Word d t) : (restrictProblem P).live w ↔ P.live w := by
  unfold DirectedProblem.live
  rw [restrict_run P w, Option.isSome_map]

private lemma restrict_bareStep (bs : BareState (SubV P)) (ℓ : Letter d) :
    P.bareStep (mapBareState P bs) ℓ = ((restrictProblem P).bareStep bs ℓ).map (mapBareState P) := by
  unfold DirectedProblem.bareStep
  have hslots : (restrictProblem P).slots bs.cur bs.pred (ℓ.1 ℓ.2) =
      restrictSlots P bs.cur bs.pred (ℓ.1 ℓ.2) := rfl
  have hcur : (mapBareState P bs).cur = bs.cur.1 := rfl
  have hpred : (mapBareState P bs).pred = bs.pred.map Subtype.val := rfl
  rw [hslots, hcur, hpred]
  cases hs : P.slots bs.cur.1 (bs.pred.map Subtype.val) (ℓ.1 ℓ.2) with
  | none =>
    have hsr : restrictSlots P bs.cur bs.pred (ℓ.1 ℓ.2) = none := by
      unfold restrictSlots; rw [hs]
    rw [hsr]; rfl
  | some u =>
    by_cases huS : u ∈ P.S
    · have hsr : restrictSlots P bs.cur bs.pred (ℓ.1 ℓ.2) = some ⟨u, huS⟩ := by
        unfold restrictSlots; rw [hs]; simp [huS]
      rw [hsr]
      dsimp only
      have hmem : u ∈ (mapBareState P bs).visited ↔ ⟨u, huS⟩ ∈ bs.visited := by
        simp only [mapBareState, mem_map, subEmb, Function.Embedding.subtype_apply]
        exact ⟨fun ⟨⟨_, _⟩, haV, ha⟩ => by subst ha; exact haV, fun h => ⟨⟨u, huS⟩, h, rfl⟩⟩
      have hS' : (⟨u, huS⟩ : SubV P) ∈ (restrictProblem P).S := mem_univ _
      by_cases hv : ⟨u, huS⟩ ∈ bs.visited
      · rw [if_neg (fun h => h.2 (hmem.2 hv)), if_neg (fun h => h.2 hv)]; rfl
      · rw [if_pos ⟨huS, mt hmem.1 hv⟩, if_pos ⟨hS', hv⟩]
        simp only [Option.map_some, Option.some.injEq, mapBareState]
        congr 1
        ext x
        simp [subEmb]
    · have hsr : restrictSlots P bs.cur bs.pred (ℓ.1 ℓ.2) = none := by
        unfold restrictSlots; rw [hs]; simp [huS]
      rw [hsr]
      dsimp only
      rw [if_neg (fun h => huS h.1)]; rfl

private lemma restrict_bareRun : ∀ {t : ℕ} (w : Word d t),
    P.bareRun w = ((restrictProblem P).bareRun w).map (mapBareState P)
  | 0, _ => by
    simp only [DirectedProblem.bareRun, Option.map_some, mapBareState,
      restrictProblem, map_singleton, subEmb, Function.Embedding.subtype_apply, Option.map_none]
  | t + 1, w => by
    change (P.bareRun (Fin.tail w)).bind (fun bs => P.bareStep bs (w 0)) =
      (((restrictProblem P).bareRun (Fin.tail w)).bind
        (fun bs => (restrictProblem P).bareStep bs (w 0))).map (mapBareState P)
    rw [restrict_bareRun (Fin.tail w)]
    cases h : (restrictProblem P).bareRun (Fin.tail w) with
    | none => rfl
    | some bs => exact restrict_bareStep P bs (w 0)

private lemma restrict_bareLiveP {t : ℕ} (w : Word d t) :
    (restrictProblem P).bareLiveP t w ↔ P.bareLiveP t w := by
  unfold DirectedProblem.bareLiveP
  rw [restrict_bareRun P w, Option.isSome_map]

private lemma restrict_allLive : ∀ (r t : ℕ) (w : Word d t),
    AllLive (restrictProblem P).bareLiveP r t w ↔ AllLive P.bareLiveP r t w
  | 0, _, _ => Iff.rfl
  | r + 1, t, w => by
    unfold AllLive
    exact forall_congr' fun ℓ =>
      and_congr (restrict_bareLiveP P (ext w ℓ)) (restrict_allLive r (t + 1) (ext w ℓ))

private lemma restrict_bareClose (r : ℕ) {t : ℕ} (w : Word d t) :
    (restrictProblem P).bareClose r w ↔ P.bareClose r w :=
  not_congr (restrict_allLive P r t w)

private lemma restrict_dampStep (Dp : V → ℝ) (rb bexp : ℕ) :
    (restrictProblem P).dampStep (fun v => Dp v.1) rb bexp = P.dampStep Dp rb bexp := by
  funext t w ℓ
  unfold DirectedProblem.dampStep
  rw [restrict_run P w]
  cases (restrictProblem P).run w with
  | none => rfl
  | some st =>
    simp only [Option.map_some, mapWalkState]
    by_cases hc : P.bareClose (rb + 1) w
    · rw [if_pos ((restrict_bareClose P (rb + 1) w).2 hc), if_pos hc]
    · rw [if_neg (mt (restrict_bareClose P (rb + 1) w).1 hc), if_neg hc]

private lemma restrict_indepSets_sum {R : Finset (SubV P)} (f : Finset V → ℝ) :
    ∑ I ∈ indepSets (restrictProblem P).G R, f (I.map (subEmb P)) =
      ∑ I ∈ indepSets P.G (R.map (subEmb P)), f I := by
  refine Finset.sum_bij' (fun I _ => I.map (subEmb P)) (fun I _ => R.filter (fun a => a.1 ∈ I))
    ?_ ?_ ?_ ?_ ?_
  · intro I hI
    simp only [indepSets, mem_filter, mem_powerset] at hI ⊢
    refine ⟨map_subset_map.2 hI.1, ?_⟩
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := mem_map.1 hx
    obtain ⟨b, hb, rfl⟩ := mem_map.1 hy
    exact hI.2 a ha b hb
  · intro I hI
    simp only [indepSets, mem_filter, mem_powerset] at hI ⊢
    refine ⟨filter_subset _ _, ?_⟩
    intro a ha b hb
    exact hI.2 a.1 (mem_filter.1 ha).2 b.1 (mem_filter.1 hb).2
  · intro I hI
    simp only [indepSets, mem_filter, mem_powerset] at hI
    ext a
    simp only [mem_filter, mem_map, subEmb, Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨_, b, hb, hba⟩
      exact Subtype.ext hba ▸ hb
    · intro ha
      exact ⟨hI.1 ha, a, ha, rfl⟩
  · intro I hI
    simp only [indepSets, mem_filter, mem_powerset] at hI
    ext x
    simp only [mem_map, mem_filter, subEmb, Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨a, ⟨_, haI⟩, rfl⟩
      exact haI
    · intro hxI
      obtain ⟨a, haR, rfl⟩ := mem_map.1 (hI.1 hxI)
      exact ⟨a, ⟨haR, hxI⟩, rfl⟩
  · intro _ _; rfl

private lemma restrict_Z (lam : ℝ) (R : Finset (SubV P)) :
    Z (restrictProblem P).G lam R = Z P.G lam (R.map (subEmb P)) := by
  unfold Z
  rw [← restrict_indepSets_sum P (fun I => lam ^ I.card)]
  exact Finset.sum_congr rfl fun I _ => by rw [card_map]

private lemma restrict_vac (lam : ℝ) (R : Finset (SubV P)) (v : SubV P) :
    vac (restrictProblem P).G lam R v = vac P.G lam (R.map (subEmb P)) v.1 := by
  unfold vac
  have herase : (R.erase v).map (subEmb P) = (R.map (subEmb P)).erase v.1 := by
    ext x
    simp only [mem_map, mem_erase, subEmb, Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨a, ⟨hne, haR⟩, rfl⟩
      exact ⟨fun h => hne (Subtype.ext h), a, haR, rfl⟩
    · rintro ⟨hne, a, haR, rfl⟩
      exact ⟨a, ⟨fun h => hne (congrArg Subtype.val h), haR⟩, rfl⟩
  rw [restrict_Z, restrict_Z, herase]

private lemma restrict_zw (lam : ℝ) {t : ℕ} (w : Word d t) :
    (restrictProblem P).zw lam w = P.zw lam w := by
  unfold DirectedProblem.zw
  rw [restrict_run P w]
  cases (restrictProblem P).run w with
  | none => rfl
  | some st => exact restrict_vac P lam st.R st.cur

open Classical in
private lemma restrict_zc (hd : 2 ≤ d) {t : ℕ} (w : Word d t) (π : Equiv.Perm (Fin d))
    (j : Fin d) :
    ((restrictProblem P).toTree hd).zc w π j = (P.toTree hd).zc w π j := by
  have e1 : ((restrictProblem P).toTree hd).zc w π j =
      if (restrictProblem P).live (ext w (π, j)) then
        (restrictProblem P).zw (lamc d) (ext w (π, j)) else 1 := rfl
  have e2 : (P.toTree hd).zc w π j =
      if P.live (ext w (π, j)) then P.zw (lamc d) (ext w (π, j)) else 1 := rfl
  rw [e1, e2]
  by_cases hl : P.live (ext w (π, j))
  · rw [if_pos ((restrict_live P (ext w (π, j))).2 hl), if_pos hl]
    exact restrict_zw P (lamc d) (ext w (π, j))
  · rw [if_neg (mt (restrict_live P (ext w (π, j))).1 hl), if_neg hl]

private lemma restrict_Aw (hd : 2 ≤ d) : ∀ (t : ℕ) (w : Word d t),
    ((restrictProblem P).toTree hd).Aw t w = (P.toTree hd).Aw t w
  | 0, _ => rfl
  | t + 1, w => by
    simp only [DeletionTree.Aw]
    rw [restrict_Aw hd t (Fin.tail w)]
    have hz : ((restrictProblem P).toTree hd).z (Fin.tail w) = (P.toTree hd).z (Fin.tail w) :=
      restrict_zw P (lamc d) (Fin.tail w)
    rw [hz]
    congr 1
    exact Finset.prod_congr rfl fun j _ => by rw [restrict_zc P hd (Fin.tail w) (w 0).1 j]

private lemma restrict_exactA (hd : 2 ≤ d) (Dp : V → ℝ) (rb bexp t : ℕ) (w : Word d t) :
    ((restrictProblem P).toTree hd).exactA
        ((restrictProblem P).dampStep (fun v => Dp v.1) rb bexp) t w =
      (P.toTree hd).exactA (P.dampStep Dp rb bexp) t w := by
  unfold DeletionTree.exactA
  rw [restrict_dampStep P Dp rb bexp, restrict_Aw P hd t w]

private def gsHom : (restrictProblem P).GS →g P.GS where
  toFun := Subtype.val
  map_rel' := fun {a b} h => ⟨h.1, a.2, b.2⟩

private def liftGSWalk : ∀ {a b : V} (ha : a ∈ P.S) (hb : b ∈ P.S),
    P.GS.Walk a b → (restrictProblem P).GS.Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, _, _, SimpleGraph.Walk.nil => SimpleGraph.Walk.nil
  | a, _, ha, hb, SimpleGraph.Walk.cons (v := c) h w =>
    SimpleGraph.Walk.cons
      (⟨h.1, mem_univ _, mem_univ _⟩ : (restrictProblem P).GS.Adj ⟨a, ha⟩ ⟨c, h.2.2⟩)
      (liftGSWalk h.2.2 hb w)

private lemma map_liftGSWalk : ∀ {a b : V} (ha : a ∈ P.S) (hb : b ∈ P.S) (w : P.GS.Walk a b),
    (liftGSWalk P ha hb w).map (gsHom P) = w
  | _, _, _, _, SimpleGraph.Walk.nil => rfl
  | _, _, _, hb, SimpleGraph.Walk.cons h w => by
    change SimpleGraph.Walk.cons h ((liftGSWalk P h.2.2 hb w).map (gsHom P)) =
      SimpleGraph.Walk.cons h w
    rw [map_liftGSWalk h.2.2 hb w]
    rfl

private lemma liftGSWalk_map : ∀ {a b : SubV P} (w : (restrictProblem P).GS.Walk a b),
    liftGSWalk P a.2 b.2 (w.map (gsHom P)) = w
  | _, _, SimpleGraph.Walk.nil => rfl
  | _, _, SimpleGraph.Walk.cons h w => by
    simp only [SimpleGraph.Walk.map_cons, liftGSWalk]
    congr 1
    exact liftGSWalk_map w

private lemma length_map_gsHom : ∀ {a b : SubV P} (w : (restrictProblem P).GS.Walk a b),
    (w.map (gsHom P)).length = w.length
  | _, _, SimpleGraph.Walk.nil => rfl
  | _, _, SimpleGraph.Walk.cons _ w => by
    simp only [SimpleGraph.Walk.map_cons, SimpleGraph.Walk.length_cons, length_map_gsHom w]

private lemma isPath_map_gsHom {a b : SubV P} (w : (restrictProblem P).GS.Walk a b) :
    (w.map (gsHom P)).IsPath ↔ w.IsPath := by
  simp only [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_map]
  exact List.nodup_map_iff Subtype.val_injective

private def gsPathEquiv (x y : SubV P) : (restrictProblem P).GS.Path x y ≃ P.GS.Path x.1 y.1 where
  toFun p := ⟨p.1.map (gsHom P), (isPath_map_gsHom P p.1).2 p.2⟩
  invFun p := ⟨liftGSWalk P x.2 y.2 p.1,
    (isPath_map_gsHom P _).1 (by rw [map_liftGSWalk]; exact p.2)⟩
  left_inv p := Subtype.ext (liftGSWalk_map P p.1)
  right_inv p := Subtype.ext (map_liftGSWalk P x.2 y.2 p.1)

private lemma restrict_greenTail (l : ℕ) (x y : SubV P) :
    Walks.greenTail (restrictProblem P).GS d l x y = Walks.greenTail P.GS d l x.1 y.1 := by
  unfold Walks.greenTail
  refine Finset.sum_equiv (gsPathEquiv P x y) ?_ ?_
  · intro p
    simp only [mem_filter, mem_univ, true_and]
    change l ≤ p.1.length ↔ l ≤ (p.1.map (gsHom P)).length
    rw [length_map_gsHom P p.1]
  · intro p _
    change ((d : ℝ)⁻¹) ^ p.1.length = ((d : ℝ)⁻¹) ^ (p.1.map (gsHom P)).length
    rw [length_map_gsHom P p.1]

private lemma restrict_cycleSum (v : SubV P) :
    cycleSum (restrictProblem P).GS d v = cycleSum P.GS d v.1 := by
  unfold cycleSum
  congr 1
  refine Finset.sum_bij' (fun u _ => u.1)
    (fun u hu => ⟨u, (mem_filter.1 hu).2.2.2⟩) ?_ ?_ ?_ ?_ ?_
  · intro u hu
    have h := (mem_filter.1 hu).2
    exact mem_filter.2 ⟨mem_univ _, h.1, v.2, u.2⟩
  · intro u hu
    have h := (mem_filter.1 hu).2
    exact mem_filter.2 ⟨mem_univ _, h.1, mem_univ _, mem_univ _⟩
  · intro u _; exact Subtype.eta u u.2
  · intro u _; rfl
  · intro u _
    rw [restrict_greenTail]

private lemma restrict_dampSandwich (Dp : V → ℝ) (n : ℕ) (hD : P.DampSandwich Dp n) :
    (restrictProblem P).DampSandwich (fun v => Dp v.1) n := by
  intro v
  rw [restrict_cycleSum P v]
  exact hD v.1

private lemma restrict_gibbsMarg (v : SubV P) :
    AH.gibbsMarg (restrictProblem P) v = AH.gibbsMarg P v.1 := by
  unfold AH.gibbsMarg AH.hardcoreProb
  have hS : (restrictProblem P).S = Finset.univ := rfl
  rw [hS, restrict_Z P, univ_map_subEmb P]
  congr 1
  have hnum := restrict_indepSets_sum P (R := (Finset.univ : Finset (SubV P)))
    (fun I => @ite ℝ (v.1 ∈ I) (Classical.propDecidable _) (lamc d ^ I.card) 0)
  rw [univ_map_subEmb P] at hnum
  rw [← hnum]
  refine Finset.sum_congr rfl fun I _ => ?_
  have hv : v.1 ∈ I.map (subEmb P) ↔ v ∈ I := by simp [subEmb]
  rw [card_map]
  by_cases h : v ∈ I
  · simp only [if_pos h, if_pos (hv.2 h)]
  · simp only [if_neg h, if_neg (mt hv.1 h)]

private lemma restrict_biasAt (v : SubV P) :
    AH.biasAt (restrictProblem P) v = AH.biasAt P v.1 := by
  unfold AH.biasAt
  rw [restrict_gibbsMarg P v]

private lemma restrict_vertexCost (v : SubV P) :
    AH.vertexCost (restrictProblem P) v = AH.vertexCost P v.1 := by
  unfold AH.vertexCost
  have hnb : (insert v ((restrictProblem P).GS.neighborFinset v)).map (subEmb P) =
      insert v.1 (P.GS.neighborFinset v.1) := by
    ext x
    simp only [mem_map, mem_insert, SimpleGraph.mem_neighborFinset, subEmb,
      Function.Embedding.subtype_apply]
    constructor
    · rintro ⟨a, rfl | hadj, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hadj.1, v.2, a.2⟩
    · rintro (rfl | hadj)
      · exact ⟨v, Or.inl rfl, rfl⟩
      · exact ⟨⟨x, hadj.2.2⟩, Or.inr ⟨hadj.1, mem_univ _, mem_univ _⟩, rfl⟩
  rw [← hnb, Finset.sum_map]
  exact Finset.sum_congr rfl fun u _ => by rw [restrict_biasAt P u]; rfl

private lemma restrict_biasCharge : ∀ (t : ℕ) (w : Word d t),
    AH.biasCharge (restrictProblem P) t w = AH.biasCharge P t w
  | 0, _ => rfl
  | t + 1, w => by
    unfold AH.biasCharge cumSum
    refine congrArg₂ (· + ·) (restrict_biasCharge t (Fin.tail w)) ?_
    have hl' : (restrictProblem P).liveP t (Fin.tail w) ↔ P.liveP t (Fin.tail w) :=
      restrict_live P (Fin.tail w)
    by_cases hl : P.liveP t (Fin.tail w)
    · rw [if_pos (hl'.2 hl), if_pos hl, restrict_run P (Fin.tail w)]
      cases (restrictProblem P).run (Fin.tail w) with
      | none => rfl
      | some st => exact restrict_vertexCost P st.cur
    · rw [if_neg (mt hl'.1 hl), if_neg hl]

end Restrict

/-- **[RESTRICT]** (`algorithm.md:7`, `RQ1-design.md` §2.2): drop `Fintype.card V ≤ n` from
`V9Hypq` by restricting the directed problem to `{v // v ∈ P.S}`. -/
theorem v9_of_v9q_proof {d : ℕ} (hd : 2 ≤ d) (H : AH.V9Hypq d hd) : AH.V9Hyp d hd := by
  obtain ⟨c, C, rb, bexp, hc, hV9q⟩ := H
  refine ⟨c, C, rb, bexp, hc, ?_⟩
  intro V _ _ P Dp n hS hD t
  let P' := restrictProblem P
  have hcard : Fintype.card (SubV P) ≤ n := by rw [card_subV P]; exact hS
  have hS' : P'.S.card ≤ n := by
    change (Finset.univ : Finset (SubV P)).card ≤ n
    rw [Finset.card_univ]
    exact hcard
  have hD' : P'.DampSandwich (fun v => ((Dp v.1 : ℚ) : ℝ)) n :=
    restrict_dampSandwich P (fun v => (Dp v : ℝ)) n hD
  have hbound := hV9q (SubV P) P' (fun v => Dp v.1) n hS' hcard hD' t
  refine le_trans (le_of_eq ?_) hbound
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases hw : P.live w
  · rw [if_pos hw, if_pos ((restrict_live P w).2 hw)]
    rw [restrict_exactA P hd (fun v => (Dp v : ℝ)) rb bexp t w, restrict_biasCharge P t w]
  · rw [if_neg hw, if_neg (mt (restrict_live P w).1 hw)]

end N
end SCStatic
end CritFPTAS
