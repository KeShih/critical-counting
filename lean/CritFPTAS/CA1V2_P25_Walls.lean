import CritFPTAS.CA1V2_P5
import CritFPTAS.CA1V2_P4
import CritFPTAS.CA1V2_P25_Volume

/-!
# CA-1 v2, P25. Wall attachments

A wall supplies a separate receiving set for each of its fixed spans
and each attached word. At a given backbone site at most one attachment
can be present. The induction below follows the successive work lists
as in P3_Geometry:29–121,216–251.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P25.Volume
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words SC.Phi.N SC.Phi.N.lemmaB_inj_aux D3 P3
set_option maxHeartbeats 850000
variable {d t g : ℕ} {b c y : Item d} {v : WWord d} {l r : Bool}

private def contains (i : ℕ) (a : SC.Phi.Rec d) := decide (a.s ≤ i ∧ i ≤ a.e)

private def Safe : Item d → Prop
  | .wd _ => True
  | .ob z u att => ∀ i, att.countP (contains i) ≤ if z ≤ i ∧ i ≤ u then 1 else 0

private theorem cl_safe {a : SC.Phi.Rec d} {mk : Bool} {xs : List (Side d)}
    (hL : b.hi ≤ a.e) (hR : a.s ≤ c.lo) (hbc : b.hi < c.lo) (hlo : b.lo ≤ b.hi) (hhi : c.lo ≤ c.hi)
    (hb : Safe b) (hc : Safe c) (hy : clNew b a mk xs l r c = some y) : Safe y := by
  unfold clNew at hy
  split at hy
  · contradiction
  dsimp only at hy
  split at hy
  · rename_i hj
    cases b <;> cases c <;> cases l <;> cases r <;>
      simp [jo,jw,attNew,SC.Phi.Rec.absorb,Item.lo,Item.hi] at hj hy hL hR hbc hlo hhi <;>
      subst y <;> simp only [Safe] at hb hc ⊢
    all_goals
      intro i
      try specialize hb i
      try specialize hc i
      simp only [List.countP_append,List.countP_cons,List.countP_nil,contains,decide_eq_true_eq]
        at hb hc ⊢
      try simp only [Nat.max_def,Nat.min_def] at *
      grind only
  · obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp hy
    trivial

open private P3.Barrier.run_wide from CritFPTAS.CA1V2_P3_Geometry
private theorem pair_safe {a : SC.Phi.Rec d} {xs : List (Side d)}
    {ls rs : Option D3.Span} {es : List (Ev d)}
    (hL : b.hi ≤ a.e) (hR : a.s ≤ c.lo) (hbc : b.hi < c.lo) (hlo : b.lo ≤ b.hi) (hhi : c.lo ≤ c.hi) (hb : Safe b)
    (hc : Safe c) (hy : nwPair g b v c a xs ls rs es = some y) :
    Safe y := by
  have hp (o o' : ROut d) (h : pairNew b v c a xs o o' = some y)
      (_hl : jLE es = isExh o) (_hr : jRE es = isExh o') : Safe y := by
    have h₁ := P3.Barrier.run_wide .L a xs o
    have h₂ := P3.Barrier.run_wide .R (applyRun .L a xs o).1 (applyRun .L a xs o).2.1 o'
    simp only [pairNew,applyRun_j] at h
    exact cl_safe (hL.trans (h₁.2.trans h₂.2)) (h₂.1.trans (h₁.1.trans hR)) hbc hlo hhi hb hc h
  unfold nwPair at hy
  split at hy
  · exact hp .none .none hy rfl rfl
  · obtain ⟨o,ho,h⟩ := Option.bind_eq_some_iff.mp hy
    exact hp o .none h (by simp [jLE,(decRun_L ho).1]) (by simp [jRE,(decRun_L ho).2,isExh])
  · obtain ⟨o,ho,h⟩ := Option.bind_eq_some_iff.mp hy
    exact hp .none o h (by simp [jLE,(decRun_R ho).2,isExh]) (by simp [jRE,(decRun_R ho).1])
  · obtain ⟨o,ho,h⟩ := Option.bind_eq_some_iff.mp hy
    obtain ⟨o',ho',h⟩ := Option.bind_eq_some_iff.mp h
    exact hp o o' h (by simp [jLE,(decRun_L ho).1,(decRun_R ho').2])
      (by simp [jRE,(decRun_L ho).2,(decRun_R ho').1])
  · contradiction



private theorem nw_safe {es : List (Ev d)}
    (hL : b.hi < v.s) (hR : v.e < c.lo) (hse : v.s ≤ v.e)
    (hlo : b.lo ≤ b.hi) (hhi : c.lo ≤ c.hi)
    (hb : Safe b) (hc : Safe c) (hy : nw g b v c es = some y) : Safe y := by
  obtain ⟨B,_,ho⟩ := Option.bind_eq_some_iff.mp hy
  cases B with
  | fin ev wi st mk =>
    simp only [nwBr,Option.some.injEq] at ho
    subst y
    trivial
  | pair ev wi xs a z tail =>
    exact pair_safe (v := v) (a := evR v ev wi) (by simp [evR]; omega) (by simp [evR]; omega)
      (by omega) hlo hhi hb hc ho
  | tp ev =>
    simp only [nwBr] at ho
    split at ho
    · cases c with
      | wd u =>
        simp only [tpNew] at ho
        split at ho <;> first | contradiction | cases ho; trivial
      | ob a z att =>
        simp only [tpNew,Option.some.injEq] at ho
        subst y
        simp only [Safe,Item.lo,Item.hi,evR] at hR hhi hc ⊢
        intro i
        specialize hc i
        simp only [List.countP_cons,contains,decide_eq_true_eq] at hc ⊢
        grind only
    · contradiction
  | tm ev i =>
    simp only [nwBr] at ho
    split at ho
    · cases b with
      | wd u =>
        simp only [tmNew] at ho
        split at ho <;> first | contradiction | cases ho; trivial
      | ob a z att =>
        simp only [tmNew,Option.some.injEq] at ho
        subst y
        simp only [Safe,Item.lo,Item.hi,evR] at hL hlo hb ⊢
        intro j
        specialize hb j
        simp only [List.countP_append,List.countP_cons,List.countP_nil,contains,
          decide_eq_true_eq] at hb ⊢
        grind only
    · contradiction

variable (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)

private theorem layer_safe (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {a : Replay d x.t} {n : ℕ} (ha : a ∈ layer L p x w n) :
    (∀ z ∈ a.work, Safe z) ∧ a.fixed.Pairwise (fun u v => u.2 < v.1) := by
  induction n generalizing a with
  | zero =>
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ha
    constructor
    · intro z hz
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp hz
      unfold D2.item
      split <;> simp [Safe]
    · have hu : ∀ i ∈ D2.support p.R s ∪ ({0,x.t} : Finset ℕ), i ≤ x.t := by
        intro i hi
        rcases mem_union.mp hi with h|h
        · exact support_bound hs i h
        · simp at h; omega
      have hp := spans_separated hu L.block.g
      rw [Finset.union_insert,Finset.union_singleton] at hp
      exact (hp.imp (by intros; omega)).filter _
  | succ n ih =>
    rw [layer_succ] at ha
    obtain ⟨a',ha',h⟩ := List.mem_flatMap.mp ha
    unfold reduce at h
    split at h
    · obtain ⟨⟨r,i⟩,hi,rfl⟩ := List.mem_map.mp h
      have hm : r ∈ moves L.block.g a'.work :=
        List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hi)
      let l : D3.Layer d := ⟨a'.work,fun _ _ => 0,[]⟩
      obtain ⟨hf,_,hy⟩ := Coordinates.move_focus (l := l) hm
      have he : a'.work = _ := (focus_spec hf).1
      have hv := (layer_valid p x L w hr hg ha').1
      have hgap := hv.gap
      rw [he] at hgap
      have h := gap_win hgap
      obtain ⟨ho,hs⟩ := ih ha'
      refine ⟨?_,hs⟩
      intro z hz
      rcases Cut.old_or_result (l := l) hm hz with hz|rfl
      · exact ho z hz
      exact nw_safe (b := r.left) (c := r.right) (v := r.word) (by omega) (by omega)
        (hv.lohi (.wd r.word) (by rw [he]; simp))
        (hv.lohi r.left (by rw [he]; simp)) (hv.lohi r.right (by rw [he]; simp))
        (ho _ (by rw [he]; simp)) (ho _ (by rw [he]; simp)) hy
    · rw [List.mem_singleton] at h
      exact h ▸ ih ha'


open D4

private theorem span_total {α : Type} (xs : List α) (f : α → D4.Span) (z : D4.Span)
    (hs : ∀ a ∈ xs, enclosed z (f a) = true)
    (hu : ∀ i, xs.countP (fun a => decide ((f a).1 ≤ i ∧ i ≤ (f a).2)) ≤ 1) :
    (xs.map fun a => spanUnits (f a)).sum ≤ spanUnits z := by
  have he : (xs.map fun a => spanUnits (f a)).sum =
      ∑ i ∈ Icc z.1 z.2, xs.countP (fun a => decide ((f a).1 ≤ i ∧ i ≤ (f a).2)) := by
    clear hu
    induction xs with
    | nil => simp
    | cons a xs ih =>
      have hm := of_decide_eq_true (hs a List.mem_cons_self)
      have hi : Icc (f a).1 (f a).2 ⊆ Icc z.1 z.2 := Icc_subset_Icc hm.1 hm.2
      have hn : (∑ i ∈ Icc z.1 z.2, if (f a).1 ≤ i ∧ i ≤ (f a).2 then 1 else 0) =
          spanUnits (f a) := by
        simp only [← mem_Icc,← sum_filter]
        rw [filter_mem_eq_inter,inter_eq_right.mpr hi]
        simp [spanUnits,Nat.card_Icc]
      rw [List.map_cons,List.sum_cons,ih (fun a ha => hs a (List.mem_cons_of_mem _ ha))]
      simp only [List.countP_cons,decide_eq_true_eq,sum_add_distrib,hn]
      omega
  rw [he]
  exact (sum_le_sum (s := Icc z.1 z.2) fun i _ => hu i).trans
    (by simp [spanUnits,Nat.card_Icc])

private theorem separate_count (xs : List D4.Span)
    (hs : xs.Pairwise (fun u v => u.2 < v.1)) (i : ℕ) :
    xs.countP (fun a => decide (a.1 ≤ i ∧ i ≤ a.2)) ≤ 1 := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨h,hp⟩ := List.pairwise_cons.mp hs
    rw [List.countP_cons]
    split
    · rename_i hx
      have he := of_decide_eq_true hx
      have hz : xs.filter (fun a => decide (a.1 ≤ i ∧ i ≤ a.2)) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro y hy
        have := h y hy
        simp only [decide_eq_true_eq]
        omega
      rw [List.countP_eq_length_filter,hz]
      exact le_rfl
    · simpa using ih hp

private def Bounded : Item d → Prop
  | .ob u v att => (att.map fun r => spanUnits (r.s,r.e)).sum ≤ spanUnits (u,v)
  | .wd _ => True

private theorem bounded_slice (lo hi : ℕ) (att : List (SC.Phi.Rec d))
    (hs : Safe (.ob lo hi att)) (z : D4.Span) : Bounded (sliceItem att z) := by
  refine span_total _ (fun a : SC.Phi.Rec d => (a.s,a.e)) z
    (fun _ ha => (List.mem_filter.mp ha).2) ?_
  intro i
  refine (List.filter_sublist (p := fun r : SC.Phi.Rec d => enclosed z (r.s,r.e))
    (l := att)).countP_le.trans ?_
  refine (hs i).trans ?_
  split <;> decide

private theorem group_bound {a : Replay d t} (xs : List (Item d))
    (hs : ∀ y ∈ xs, Safe y) (ws : List (WWord d)) :
    ∀ bs ∈ group g a xs ws, ∀ b ∈ bs, Bounded b.terminal := by
  induction xs generalizing ws with
  | nil =>
    rw [group]
    split <;> simp
  | cons y ys ih =>
    have hr := ih (fun y hy => hs y (List.mem_cons_of_mem _ hy))
    have hy := hs y List.mem_cons_self
    cases y with
    | ob lo hi att =>
      intro bs hbs b hb
      rw [group] at hbs
      obtain ⟨rs,h,rfl⟩ := List.mem_map.mp hbs
      rcases List.mem_append.mp hb with hb|hb
      · unfold wallBlocks at hb
        split at hb
        · contradiction
        rcases List.mem_cons.mp hb with rfl|hb
        · exact bounded_slice lo hi att hy _
        obtain ⟨z,_,rfl⟩ := List.mem_map.mp hb
        exact bounded_slice lo hi att hy z
      · exact hr [] rs h b hb
    | wd u =>
      rw [group]
      split
      · simp
      have hl : ∀ bs ∈ (group g a ys []).map (⟨ws,.wd u⟩ :: ·), ∀ b ∈ bs,
          Bounded b.terminal := by
        intro bs hbs b hb
        obtain ⟨rs,h,rfl⟩ := List.mem_map.mp hbs
        rcases List.mem_cons.mp hb with rfl|hb
        · trivial
        exact hr [] rs h b hb
      split
      · intro bs h
        exact (List.mem_append.mp h).elim (hl bs) (hr _ bs)
      · exact hl

/-- The same bound applies with an incoming stretch and after filtering
to only fixed spans touching the new support. -/
theorem wall_bound_of_group (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    {a : Replay d x.t} {n : ℕ} (ha : a ∈ layer L p x w n)
    {bs : List (Block d)} (hbs : bs ∈ group L.block.g a a.work [])
    {B : Block d} (hb : B ∈ bs) {lo hi : ℕ} {att : List (SC.Phi.Rec d)}
    (he : B.terminal = .ob lo hi att) :
    wallUnits (restrictTo L.block.g p.R a B) att ≤
      spanUnits B.span + spanUnits (lo,hi) := by
  obtain ⟨hs,hp⟩ := layer_safe L p x w hr hg ha
  have ht := group_bound a.work hs [] bs hbs B hb
  rw [he] at ht
  refine Nat.add_le_add ?_ ht
  refine span_total _ id B.span ?_ ?_
  · intro u hu
    exact (Bool.and_eq_true_iff.mp (List.mem_filter.mp hu).2).1
  · exact separate_count _ (hp.filter _)

end CritFPTAS.CA1V2J.P25.Volume
end
