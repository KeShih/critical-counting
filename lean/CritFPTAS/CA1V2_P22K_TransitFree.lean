import CritFPTAS.CA1V2_P22K_TransitHistI

/-! # P22K. Grouping one free block after a time shift

A single free block contains every word and no paid site. In a matching run the
words stay in order, and each obstacle begins at a permanent site. Agreement of
permanent sites on the interval therefore makes the words consecutive again.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A1.P2.Transit.Run
open Finset AH AH.N ReadoutAsm CA2 SC.Phi SC.Words P21
open SC.Phi.N.lemmaB_inj_aux P16.altAgy.W2 A22.Back
open private P7.Shuffle.grouped_transfer P7.Shuffle.word_mem from CritFPTAS.CA1V2_P7_Shuffle
open private P4.Account P4.accounts P4.Closed P4.Slices P4.grouped_slices from CritFPTAS.CA1V2_P4
open private P21.Slice.ends P21.Slice.defer P21.Slice.Pending from CritFPTAS.CA1V2_P21_Slice
set_option maxHeartbeats 750000
set_option maxRecDepth 4096
variable {d t g k : ℕ} {L : Plan d} {p : Par} {x : Instc d} {v w : Word d x.t}
  {P Q : Finset ℕ} {B C : D4.Block d} {a b : CA2.Replay d t}

namespace Free

private theorem lo_sorted (ha : Good g P a) :
    a.work.Pairwise (fun y z => y.lo < z.lo) := by
  apply List.Pairwise.imp_of_mem _ (P3.separated ha.inv.gap ha.inv.lohi)
  intro y _ hy _ h
  have := ha.inv.lohi y hy
  omega

private theorem sorted (ha : Good g P a) :
    (words a.work).Pairwise (fun u v => u.s < v.s) := by
  unfold words
  apply List.pairwise_filterMap.mpr
  apply (lo_sorted ha).imp
  intro y z h u hu v hv
  cases y <;> cases z <;> cases hu <;> cases hv
  exact h

private theorem ordered (ha : Good g P a) (hb : Good g Q b) (hm : ItemMatch k a b) :
    words b.work = (words a.work).map (shW k) := by
  classical
  apply list_eq_of_pairwise_lt_toFinset_eq (fun u => u.s) (sorted hb)
  · apply List.pairwise_map.mpr
    exact (sorted ha).imp fun {_ _} h => Nat.add_lt_add_right h k
  · ext v
    simp only [List.mem_toFinset,List.mem_map]
    constructor
    · intro h
      obtain ⟨u,hu,he⟩ := (hm.1 v).mp (P7.Shuffle.word_mem h)
      exact ⟨u,mem_words hu,he⟩
    · rintro ⟨u,hu,he⟩
      exact mem_words ((hm.1 v).mpr ⟨u,P7.Shuffle.word_mem hu,he⟩)

private theorem source_info {a : CA2.Replay d x.t} (hr : Reachable L p x v a)
    (hB : [B] ∈ D4.group L.block.g a a.work []) (hk : D4.kind B.terminal ≠ .wall) :
    (∀ n, ¬ Paid a n) ∧ (∀ u ∈ B.stretch, ∃ i, u.st = .CD i) ∧
      ∃ u, B.terminal = .wd u ∧ words a.work = B.stretch ++ [u] := by
  have ha := hr.good
  have hg : 1 ≤ L.block.g := le_trans (by decide) hr.hg
  obtain ⟨n,hn⟩ := hr.mem
  have hc := P4.accounts hr.hd p x L v hr.hr hr.hg hn
  obtain ⟨_,hdone⟩ := P4.grouped_slices hg ha.inv ha.bound hc (ws := []) (xs := a.work)
    (by simp) (by simp) (P3.separated ha.inv.gap ha.inv.lohi) hB
  have ht : P7.Shuffle.Transfer a a.work B.work := by
    have ht := P7.Shuffle.grouped_transfer hg ha.inv hc ha.bound (List.Subset.refl _) hB
    simpa using ht
  obtain ⟨u,hu⟩ : ∃ u, B.terminal = .wd u := by
    cases e : B.terminal with
    | ob => exact (hk (by rw [e]; rfl)).elim
    | wd => exact ⟨_,rfl⟩
  refine ⟨?_,(hdone _ List.mem_cons_self).1,u,hu,?_⟩
  · intro n hn
    obtain ⟨y,hy,hh⟩ := ht.cover n hn (ha.pin n (Or.inr hn))
    cases y with
    | ob => simp [D4.Block.work,hu] at hy
    | wd => contradiction
  · rw [← ht.free]
    simp [words,D4.Block.work,hu,List.filterMap_map]

private theorem words_sublist (ys : List (Item d)) :
    ((words ys).map Item.wd).Sublist ys := by
  induction ys with
  | nil => exact .slnil
  | cons y ys ih =>
    cases y with
    | ob => exact .cons _ ih
    | wd => exact .cons_cons _ ih

private theorem obstacles_only {ys : List (Item d)}
    (ho : ∀ y ∈ ys, isOb y = true) : words ys = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro u hu
  exact Bool.noConfusion (ho _ (P7.Shuffle.word_mem hu))

private theorem split {ys : List (Item d)} {z : D2.Span}
    (hs : ys.Pairwise fun y y' => y.lo < y'.lo)
    (he : ∀ y ∈ ys, isOb y = false ↔ z.1 ≤ y.lo ∧ y.lo ≤ z.2) :
    ∃ l r, ys = l ++ ((words ys).map Item.wd ++ r) ∧
      (∀ y ∈ l, isOb y = true ∧ y.lo < z.1) ∧ (∀ y ∈ r, isOb y = true) := by
  induction ys with
  | nil => exact ⟨[],[],rfl,by simp,by simp⟩
  | cons y ys ih =>
    obtain ⟨hmin,hs⟩ := List.pairwise_cons.mp hs
    obtain ⟨l,r,hys,hl,hr⟩ := ih hs (fun u hu => he u (List.mem_cons_of_mem _ hu))
    have hy := he y List.mem_cons_self
    cases y with
    | wd u =>
      have hl' : l = [] := by
        apply List.eq_nil_iff_forall_not_mem.mpr
        intro x hx
        have h1 := (hl _ hx).2
        have h2 := hmin x (by rw [hys]; exact List.mem_append_left _ hx)
        have h3 := (hy.mp rfl).1
        omega
      subst l
      exact ⟨[],r,congrArg (List.cons _) hys,by simp,hr⟩
    | ob a b att =>
      by_cases ha : (Item.ob a b att).lo < z.1
      · refine ⟨.ob a b att :: l,r,congrArg (List.cons _) hys,?_,hr⟩
        exact List.forall_mem_cons.mpr ⟨⟨rfl,ha⟩,hl⟩
      have hb : z.2 < (Item.ob a b att).lo :=
        lt_of_not_ge (fun h => Bool.noConfusion (hy.mpr ⟨le_of_not_gt ha,h⟩))
      have ho : ∀ y ∈ Item.ob a b att :: ys, isOb y = true := by
        intro y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · rfl
        apply Bool.eq_true_of_not_eq_false
        intro h
        have := (he _ (List.mem_cons_of_mem _ hy)).mp h
        exact (not_lt_of_ge this.2) (hb.trans (hmin _ hy))
      exact ⟨[],_,by rw [obstacles_only ho]; rfl,by simp,ho⟩

private theorem empty_group (g : ℕ) (hp : ∀ n, ¬ Paid b n)
    {ys : List (Item d)} (ho : ∀ y ∈ ys, isOb y = true) : [] ∈ D4.group g b ys [] := by
  induction ys with
  | nil => simp [D4.group]
  | cons y ys ih =>
    specialize ih (fun y hy => ho y (List.mem_cons_of_mem _ hy))
    cases y with
    | wd => exact (Bool.noConfusion (ho _ List.mem_cons_self))
    | ob l r att =>
      have hy : ((b.walls.filter (D4.enclosed (l,r))).toFinset.biUnion fun z => Icc z.1 z.2) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro n hn
        obtain ⟨u,hu,hn⟩ := mem_biUnion.mp hn
        exact hp n ⟨u,(List.mem_filter.mp (List.mem_toFinset.mp hu)).1,hn⟩
      have hsp : D2.spans g t ∅ = [] := by simp [D2.spans,D2.runStarts,D2.closeSet]
      have he : D4.wallBlocks g b l r att [] = [] := by
        simp only [D4.wallBlocks,D4.wallSpans,hy]
        simp [hsp]
      rw [D4.group,he]
      exact List.mem_map.mpr ⟨_,ih,rfl⟩

private theorem middle_group (g : ℕ) (b : CA2.Replay d t)
    (hc : ∀ u ∈ C.stretch, ∃ i, u.st = .CD i) (hk : D4.kind C.terminal ≠ .wall) :
    [C] ∈ D4.group g b C.work [] := by
  have hpend : P21.Slice.Pending C.stretch := by
    intro u hu
    obtain ⟨i,hi⟩ := hc u hu
    rw [hi]
    exact ⟨rfl,rfl⟩
  rcases C with ⟨ws,y⟩
  cases y with
  | ob => exact (hk rfl).elim
  | wd u =>
    have hd : u.st.unfinished = false := by
      change kindOf u.st ≠ .wall at hk
      cases e : u.st <;> simp [e,kindOf,WSt.unfinished] at hk ⊢
    change [⟨ws,.wd u⟩] ∈ D4.group g b (ws.map Item.wd ++ [.wd u]) []
    apply P21.Slice.defer (us := []) (ys := [.wd u]) hpend
    rw [List.nil_append,D4.group,if_neg (by simp [hd])]
    split <;> simp [D4.group]

private theorem regroup (hb : Good g Q b)
    (hp : ∀ n, ¬ Paid b n) (hs : ∀ n ∈ Q, C.span.1 ≤ n → n ≤ C.span.2 → False)
    (hc : ∀ u ∈ C.stretch, ∃ i, u.st = .CD i) (hk : D4.kind C.terminal ≠ .wall)
    (hw : (words b.work).map Item.wd = C.work) : [C] ∈ D4.group g b b.work [] := by
  have sub := words_sublist b.work
  rw [hw] at sub
  have hm := (P21.Slice.ends (B := C) ((P3.separated hb.inv.gap hb.inv.lohi).sublist sub)
    (fun y hy => hb.inv.lohi _ (sub.subset hy))).2.2
  have he (y : Item d) (hy : y ∈ b.work) :
      isOb y = false ↔ C.span.1 ≤ y.lo ∧ y.lo ≤ C.span.2 := by
    constructor
    · intro ho
      have hmem : y ∈ C.work := by
        rw [← hw]
        cases y with
        | ob => contradiction
        | wd u => exact List.mem_map_of_mem (mem_words hy)
      exact ⟨(hm y hmem).1,(hb.inv.lohi _ hy).trans (hm y hmem).2⟩
    · intro h
      by_contra ho
      have pin : y.lo ∈ Q ∨ Paid b y.lo := hb.left y hy (Bool.eq_true_of_not_eq_false ho)
      exact hs _ (pin.resolve_right (hp _)) h.1 h.2
  obtain ⟨l,r,hy,hl,hr⟩ := split (lo_sorted hb) he
  rw [hw] at hy
  apply (Slice.group_cut (U := []) (V := []) hk).mpr
  exact ⟨l,r,hy,empty_group g hp (fun y h => (hl y h).1),middle_group g b hc hk,empty_group g hp hr⟩

private theorem kind_shift (k : ℕ) (u : WWord d) :
    D4.kind (.wd (shW k u)) = D4.kind (.wd u) := by
  change kindOf (shSt k u.st) = kindOf u.st
  cases u.st <;> rfl

private theorem span_shift (k : ℕ) (ws : List (WWord d)) (u : WWord d) :
    (D4.Block.mk (ws.map (shW k)) (.wd (shW k u))).span =
    spanShift k (D4.Block.mk ws (.wd u)).span := by
  cases ws <;> rfl

private theorem work_shift (k : ℕ) (ws : List (WWord d)) (u : WWord d) :
    (D4.Block.mk (ws.map (shW k)) (.wd (shW k u))).work =
    (D4.Block.mk ws (.wd u)).work.map (shI k) := by
  simp only [D4.Block.work,List.map_append,List.map_cons,List.map_nil,List.map_map]
  rfl

end Free

theorem single_free_group (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (i : Gp L p x v [B]) (j : Path.Index d x.t) (hj : j ∈ Path.indices L p x (permanents x.P w))
    (rev : Bool) (k : ℕ) (z : D2.Span) (hB : B.span = if rev then spanShift k z else z)
    (hchart : turn rev (Chart L.block.g x.t k z) (permanents x.P v) (permanents x.P w))
    (hitem : turn rev (ItemMatch k) (runAt L p x v i.val) (runAt L p x w j))
    (hclear : ClearFree L x v [B]) (hk : D4.kind B.terminal ≠ .wall) :
    ∃ C : D4.Block d, C.span = (if rev then z else spanShift k z) ∧
      D4.kind C.terminal ≠ .wall ∧ turn rev (fun xs ys : List (Item d) => ys = xs.map (shI k)) B.work C.work ∧
      (let a := runAt L p x w j; [C] ∈ D4.group L.block.g a a.work []) := by
  have ha : Reachable L p x v (runAt L p x v i.val) :=
    ⟨hd,hr,hg,rounds L p x (permanents x.P v),Slice.final_mem i.property.1⟩
  have hb : Reachable L p x w (runAt L p x w j) :=
    ⟨hd,hr,hg,rounds L p x (permanents x.P w),Slice.final_mem hj⟩
  obtain ⟨hpaid,hcd,u,hu,he⟩ := Free.source_info ha i.property.2 hk
  have gap := hclear B List.mem_cons_self hk
  have hk' : D4.kind (.wd u) ≠ .wall := hu ▸ hk
  have hspan : (D4.Block.mk B.stretch (.wd u)).span = B.span := by rw [← hu]
  have hwork : (D4.Block.mk B.stretch (.wd u)).work = B.work := by rw [← hu]
  cases rev <;> simp only [Bool.false_eq_true,↓reduceIte,turn] at hB hchart hitem ⊢
  · let C := D4.Block.mk (B.stretch.map (shW k)) (.wd (shW k u))
    have hC : C.span = spanShift k z :=
      (Free.span_shift k B.stretch u).trans (congrArg (spanShift k) (hspan.trans hB))
    have hc : D4.kind C.terminal ≠ .wall := by
      change D4.kind (.wd (shW k u)) ≠ .wall
      rwa [Free.kind_shift]
    refine ⟨C,hC,hc,?_,Free.regroup hb.good ?_ ?_ ?_ hc ?_⟩
    · rw [← hwork]
      exact Free.work_shift k _ _
    · intro n hn
      obtain ⟨r,hr,_⟩ := (hitem.2.1 n).mp hn
      exact hpaid r hr
    · intro n hn h₁ h₂
      rw [hC] at h₁ h₂
      simp only [spanShift] at h₁ h₂
      have ht := hchart.room.bound
      have hpin := (hchart.pins (n-k) (by omega) (by omega)).mpr (by rwa [Nat.sub_add_cancel (by omega : k ≤ n)])
      have := gap _ hpin
      rw [hB] at this
      omega
    · intro y hy
      obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
      obtain ⟨n,hn⟩ := hcd z hz
      exact ⟨n+k,by change shSt k z.st = _; rw [hn]; rfl⟩
    · rw [Free.ordered ha.good hb.good hitem,he]
      simp [C,D4.Block.work]
  · have eq := Free.ordered hb.good ha.good hitem
    rw [he] at eq
    obtain ⟨ws,us,hw,hws,hus⟩ := List.append_eq_map_iff.mp eq
    obtain ⟨u',rfl,hu'⟩ := List.map_eq_singleton_iff.mp hus
    let C := D4.Block.mk ws (.wd u')
    have hC : C.span = z := by
      have hh := Free.span_shift k ws u'
      rw [hws,hu',hspan,hB] at hh
      simp only [spanShift,Prod.mk.injEq,Nat.add_right_cancel_iff] at hh
      exact Prod.ext hh.1.symm hh.2.symm
    have hc : D4.kind C.terminal ≠ .wall := by
      rw [← hu',Free.kind_shift] at hk'
      exact hk'
    refine ⟨C,hC,hc,?_,Free.regroup hb.good ?_ ?_ ?_ hc ?_⟩
    · have hh := Free.work_shift k ws u'
      rw [hws,hu',hwork] at hh
      exact hh
    · intro n hn
      exact hpaid (n+k) ((hitem.2.1 _).mpr ⟨n,hn,rfl⟩)
    · intro n hn h₁ h₂
      rw [hC] at h₁ h₂
      have ht := hchart.room.bound
      have hpin := (hchart.pins n (by omega) (by omega)).mp hn
      have := gap _ hpin
      rw [hB] at this
      simp only [spanShift] at this
      omega
    · intro y hy
      have hy' : shW k y ∈ B.stretch := hws ▸ List.mem_map_of_mem hy
      obtain ⟨n,hn⟩ := hcd _ hy'
      change shSt k y.st = .CD n at hn
      cases e : y.st <;> simp [shSt,e] at hn ⊢
    · rw [hw]
      simp [C,D4.Block.work]

#print axioms single_free_group

end CritFPTAS.CA1V2J.P22.K.A1.P2.Transit.Run
end
