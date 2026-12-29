import CritFPTAS.CA1V2_P22K_A2_2b2_cx_Merge
import CritFPTAS.CA1V2_P16_alt_agy_W2ReqComp

/-!
# Reduction of the history splice to wall paths

Separate all free blocks using the P16 equivalences. On the two remaining
wall lists the source is determined by the two recipes. Blockwise event
lists suffice to recover the routes even across a shared obstacle.

Sources: words.md:142, CA1V2_P16_alt_agy_W2Blocks.lean:719,
CA1V2_P16_alt_agy_W2ReqComp.lean:503–527,589–617.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.K.A22.Back
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words P21 P16 P16.altAgy.W2
open P21.Occurrence P21.Slice P21.Path P21.Transport
open private P22.K.m_pos from CritFPTAS.CA1V2_P22K_T
open private P4.Has P4.region P4.Account P4.accounts P4.Account.cover
  P4.Slices P4.Slices.cover P4.grouped_slices from CritFPTAS.CA1V2_P4
set_option maxHeartbeats 900000
set_option maxRecDepth 4096
variable {d m t : ℕ} {L : Plan d} {p : Par} {x : Instc d} {w : Word d x.t}
  {bs cs : List (D4.Block d)}

def OnlyWalls (bs : List (D4.Block d)) : Prop :=
  ∀ B ∈ bs, D4.kind B.terminal = .wall

def PureJoin : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x → ∀ w : Word d x.t, x.P.live w →
    ∀ bs cs : List (D4.Block d), Separated (plan hd Q ε h) bs cs →
    OnlyWalls bs → OnlyWalls cs → bs ≠ [] → cs ≠ [] → Join (plan hd Q ε h) p x w bs cs

private theorem sides (hs : Separated L bs cs) :
    bs.Pairwise (fun a b => a.span.2 + L.block.g < b.span.1) ∧
    cs.Pairwise (fun a b => a.span.2 + L.block.g < b.span.1) := by
  classical
  have hf := mergeBlocks_filter (fun B => decide (B ∈ bs)) bs cs
    (fun B hb => decide_eq_true hb) (fun B hb => decide_eq_false (fun hh => hs.2.2 B hh hb))
  exact ⟨hf.1 ▸ hs.1.filter (fun B => decide (B ∈ bs)),
    hf.2 ▸ hs.1.filter (fun B => !decide (B ∈ bs))⟩

private theorem filtered (hs : Separated L bs cs) (f : D4.Block d → Bool) :
    Separated L (bs.filter f) (cs.filter f) ∧
    mergeBlocks (bs.filter f) (cs.filter f) = (mergeBlocks bs cs).filter f := by
  classical
  let sel (B : D4.Block d) := decide (B ∈ bs)
  have hf := mergeBlocks_filter sel bs cs
    (fun B hb => decide_eq_true hb) (fun B hb => decide_eq_false (fun hh => hs.2.2 B hh hb))
  have hp := hs.1.filter f
  have ho (B) (hb : B ∈ (mergeBlocks bs cs).filter f) := hs.2.1 B (List.mem_filter.mp hb).1
  have he := mergeBlocks_eq_of_pairwise L.block.g _ sel hp ho
  rw [List.filter_comm sel, List.filter_comm (fun B => !sel B), hf.1, hf.2] at he
  refine ⟨⟨by rw [he]; exact hp,by rw [he]; exact ho,?_⟩,he⟩
  exact fun B hb hc => hs.2.2 B (List.mem_filter.mp hb).1 (List.mem_filter.mp hc).1

private theorem filtered_join (hs : Separated L bs cs) (f : D4.Block d → Bool)
    (hj : Join L p x w (bs.filter f) (cs.filter f)) :
    ∃ F : Gp L p x w (bs.filter f) × Gp L p x w (cs.filter f) →
      Gp L p x w ((mergeBlocks bs cs).filter f),
      Function.Injective F ∧ ∀ z, Carries L p x w (bs.filter f) z.1.val (F z).val ∧
        Carries L p x w (cs.filter f) z.2.val (F z).val := by
  rw [← (filtered hs f).2]
  exact hj

private theorem transport_three {a b c e : CA2.Replay d t} {g R : ℕ} {B : D4.Block d}
    (h1 : changeTape b (D4.restrictTo g R a B) = D4.restrictTo g R b B)
    (h2 : changeTape c (D4.restrictTo g R b B) = D4.restrictTo g R c B)
    (h3 : changeTape e (D4.restrictTo g R c B) = D4.restrictTo g R e B) :
    changeTape e (D4.restrictTo g R a B) = D4.restrictTo g R e B := by
  rw [← h2,← h1,twice,twice] at h3
  exact h3

theorem wallJoin_of_pure (hj : PureJoin) : WallJoin := by
  classical
  intro d m hd Q ε h p x hx w hw bs cs hs hb hc hbw hcw
  let L := plan hd Q ε h
  let F (B : D4.Block d) := decide (D4.kind B.terminal = .wall)
  let G (B : D4.Block d) := !F B
  let θ : Fin x.t → Fin m := fun _ => ⟨0,P22.K.m_pos Q⟩
  have only (us : List (D4.Block d)) : OnlyWalls (us.filter F) :=
    fun _ hB => of_decide_eq_true (List.mem_filter.mp hB).2
  have ne {us : List (D4.Block d)} (hu : HasWall us) : us.filter F ≠ [] := by
    obtain ⟨B,hB,he⟩ := hu
    exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hB,decide_eq_true he⟩ : B ∈ us.filter F)
  have clear {us : List (D4.Block d)} (hu : ClearFree L x w us) : ClearFree L x w (us.filter G) :=
    fun B hB => hu B (List.mem_filter.mp hB).1
  have noWall : ¬ HasWall (cs.filter G) := by
    rintro ⟨B,hB,he⟩
    simpa [G,F,he] using (List.mem_filter.mp hB).2
  have spl {us : List (D4.Block d)} (hu : ClearFree L x w us) (B) (hB : B ∈ us) (he : F B = false) :
      D4.kind B.terminal ≠ .wall ∧ ∀ n ∈ permanents x.P w,
        n + L.block.g < B.span.1 ∨ B.span.2 + L.block.g < n :=
    ⟨of_decide_eq_false he,hu B hB (of_decide_eq_false he)⟩
  have hbc : ClearFree L x w (mergeBlocks bs cs) :=
    fun B hB => ((mergeBlocks_mem_iff bs cs B).mp hB).elim (hb B) (hc B)
  obtain ⟨eb,hb'⟩ := grouped_split_equiv hd Q ε h p x hx w hw θ bs F (sides hs).1 (spl hb)
  obtain ⟨ec,hc'⟩ := grouped_split_equiv hd Q ε h p x hx w hw θ cs F (sides hs).2 (spl hc)
  obtain ⟨ez,hz'⟩ := grouped_split_equiv hd Q ε h p x hx w hw θ _ F hs.1 (spl hbc)
  obtain ⟨u,hu,hu'⟩ := filtered_join hs F
    (hj hd Q ε h p x hx w hw _ _ (filtered hs F).1 (only bs) (only cs) (ne hbw) (ne hcw))
  obtain ⟨v,hv,hv'⟩ := filtered_join hs G
    (join_free hd Q ε h p x w hx hw (filtered hs G).1 (clear hc) noWall)
  let z (a : Gp L p x w bs × Gp L p x w cs) :=
    ez.symm (u ((eb a.1).1,(ec a.2).1),v ((eb a.1).2,(ec a.2).2))
  refine ⟨z,?_,?_⟩
  · intro a b he
    obtain ⟨e1,e2⟩ := Prod.mk.inj (ez.symm.injective he)
    obtain ⟨e11,e12⟩ := Prod.mk.inj (hu e1)
    obtain ⟨e21,e22⟩ := Prod.mk.inj (hv e2)
    exact Prod.ext (eb.injective (Prod.ext e11 e21)) (ec.injective (Prod.ext e12 e22))
  intro a
  have hz := hz' (z a)
  unfold z at hz
  rw [ez.apply_symm_apply] at hz
  have hu0 := hu' ((eb a.1).1,(ec a.2).1)
  have hv0 := hv' ((eb a.1).2,(ec a.2).2)
  constructor
  · intro B hB
    have hm := (mergeBlocks_mem_iff bs cs B).mpr (Or.inl hB)
    cases hh : F B with
    | true =>
      have hB' := List.mem_filter.mpr ⟨hB,hh⟩
      exact transport_three ((hb' a.1).1 B hB').1 (hu0.1 B hB')
        (hz.1 B (List.mem_filter.mpr ⟨hm,hh⟩)).2.1
    | false =>
      have hg : G B = true := by simp [G,hh]
      have hB' := List.mem_filter.mpr ⟨hB,hg⟩
      exact transport_three ((hb' a.1).2 B hB').1 (hv0.1 B hB')
        (hz.2 B (List.mem_filter.mpr ⟨hm,hg⟩)).2.1
  · intro B hB
    have hm := (mergeBlocks_mem_iff bs cs B).mpr (Or.inr hB)
    cases hh : F B with
    | true =>
      have hB' := List.mem_filter.mpr ⟨hB,hh⟩
      exact transport_three ((hc' a.2).1 B hB').1 (hu0.2 B hB')
        (hz.1 B (List.mem_filter.mpr ⟨hm,hh⟩)).2.1
    | false =>
      have hg : G B = true := by simp [G,hh]
      have hB' := List.mem_filter.mpr ⟨hB,hg⟩
      exact transport_three ((hc' a.2).2 B hB').1 (hv0.2 B hB')
        (hz.2 B (List.mem_filter.mpr ⟨hm,hg⟩)).2.1


open P21.SourceCut

/-- The code of a block ignores the indices in the exterior-dependent
branch lists. It still distinguishes branches for a fixed start. -/
def keys (B : D4.Block d) (q : List (Path.Choice d)) :=
  (q.filter fun c => D4.inside B.span c.1.word.s).map fun c => (c.1.word.s,c.1.events)

open Classical in
def owns (us : List (D4.Block d)) (n : ℕ) : Bool :=
  decide (∃ B ∈ us, D4.inside B.span n = true)

private theorem owns_iff {n : ℕ} :
    owns bs n = true ↔ ∃ B ∈ bs, n ∈ Icc B.span.1 B.span.2 := by
  simp [owns,D4.inside]

private theorem cross (hs : Separated L bs cs)
    {B C : D4.Block d} (hb : B ∈ bs) (hc : C ∈ cs) :
    B.span.2 + L.block.g < C.span.1 ∨ C.span.2 + L.block.g < B.span.1 := by
  have ne : B ≠ C := fun h => hs.2.2 B hb (h.symm ▸ hc)
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp ((mergeBlocks_mem_iff bs cs B).mpr (Or.inl hb))
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp ((mergeBlocks_mem_iff bs cs C).mpr (Or.inr hc))
  rcases lt_trichotomy i j with h | rfl | h
  · exact Or.inl (hs.1.rel_get_of_lt h)
  · exact (ne rfl).elim
  · exact Or.inr (hs.1.rel_get_of_lt h)

theorem right_owns (hs : Separated L bs cs) {n : ℕ} (hc : owns cs n = true) :
    SourceCut.compl (owns bs) n = true := by
  rw [SourceCut.compl,Bool.not_eq_true']
  by_contra! hh
  obtain ⟨C,hC,hc⟩ := owns_iff.mp hc
  obtain ⟨B,hB,hb⟩ := owns_iff.mp (Bool.eq_true_of_not_eq_false hh)
  have := cross hs hB hC
  rw [mem_Icc] at hb hc
  omega

section Branches
variable (hd : 2 ≤ d) (Q : Quadrature d m) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
include hd Q hr hg

theorem grouped_confined (i : Gp L p x w bs) : Confined p.R (owns bs) i.val.1 := by
  let θ : Fin x.t → Fin m := fun _ => ⟨0,P22.K.m_pos Q⟩
  have ha : runAt L p x w i.val ∈ P3.layer L p x w
      (CA1V2J.rounds L p x (permanents x.P w)) := Slice.final_mem i.property.1
  obtain ⟨l,hl,_⟩ := P3.layer_replay Q L p x w θ _ ha
  have halloc := P7.Shuffle.allocate hd hr hg Q θ ha hl i.property.2
  have hinv := (P3.layer_valid p x L w hr hg ha).1
  have hacc := P4.accounts hd p x L w hr hg ha
  obtain ⟨hs,_⟩ := P4.grouped_slices (by omega : 1 ≤ L.block.g) hinv
    (P21.Gap.bounded hr hg ha) hacc (ws := []) (xs := (runAt L p x w i.val).work)
    (by simp) (by simp) (P3.separated hinv.gap hinv.lohi) i.property.2
  intro n hn
  rw [← Slice.source_eq L p x (permanents x.P w) i.val] at hn
  obtain ⟨u,hu,hnu⟩ := P4.Slices.cover hs n hn (P4.Account.cover hacc n hn)
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hu
  obtain ⟨B,hB,hyB⟩ := List.mem_flatMap.mp hy
  obtain ⟨hlo,hhi⟩ := halloc.inside B hB y hyB
  have hi := mem_Icc.mp hnu
  exact owns_iff.mpr ⟨B,hB,mem_Icc.mpr ⟨hlo.trans hi.1,hi.2.trans hhi⟩⟩

theorem grouped_covered (i : Gp L p x w bs) :
    ∀ c ∈ i.val.2, ∃ B ∈ bs, D4.inside B.span c.1.word.s = true := by
  let θ : Fin x.t → Fin m := fun _ => ⟨0,P22.K.m_pos Q⟩
  let P := permanents x.P w
  have ha : runAt L p x w i.val ∈ P3.layer L p x w (CA1V2J.rounds L p x P) :=
    Slice.final_mem i.property.1
  obtain ⟨l,hl,_⟩ := P3.layer_replay Q L p x w θ _ ha
  have halloc := P7.Shuffle.allocate hd hr hg Q θ ha hl i.property.2
  have hc := P7.Shuffle.Allocation.covers_work halloc hd hr hg ha i.property.2
  obtain ⟨hv,ys,ht,_⟩ := (Path.mem_indices L p x P).mp i.property.1
  have h0 : CA1V2J.start L p x P i.val.1.src ∈ P3.layer L p x w 0 := by
    simp only [P3.layer, Function.iterate_zero_apply]
    exact List.mem_map.mpr ⟨_,hv.mem,rfl⟩
  exact route_steps_covered hd hr hg h0 ht hc

theorem grouped_ext (i j : Gp L p x w bs) (he : i.val.1 = j.val.1)
    (hk : ∀ B ∈ bs, keys B i.val.2 = keys B j.val.2) : i = j := by
  obtain ⟨hp,ho⟩ := pairwise_of_grouped hd L p x hr hg w i
  obtain ⟨_,_,hi,_⟩ := (Path.mem_indices L p x _).mp i.property.1
  obtain ⟨_,_,hj,_⟩ := (Path.mem_indices L p x _).mp j.property.1
  rw [he] at hi
  exact Subtype.ext (Prod.ext he (route_eq_of_block_filters hp ho hi hj
    (grouped_covered hd Q hr hg i) (grouped_covered hd Q hr hg j) hk))

end Branches


open private P3.not_touched from CritFPTAS.CA1V2_P3_Initial

/-- Sentinel insertion does not change the gap test for an additional
source supported entirely beyond the block's enlarged span. -/
theorem fixed_local {g : ℕ} {U V : Finset ℕ} (P : Finset ℕ) (B : D4.Block d)
    (hg : 1 ≤ g) (hu : ∀ i ∈ U, i ≤ t) (hv : ∀ i ∈ V, i ≤ t)
    (hgap : ∀ i ∈ V, i + g < B.span.1 ∨ B.span.2 + g < i)
    (f : D2.Span → Bool) (hf : ∀ z, f z = true → D4.enclosed B.span z = true) :
    (D2.fixedSpans g t P (U ∪ V)).filter f = (D2.fixedSpans g t P U).filter f := by
  let U' := insert 0 (insert t U)
  have hu' : ∀ i ∈ U', i ≤ t := by
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact Nat.zero_le _
    rcases mem_insert.mp hi with rfl | hi
    · exact le_rfl
    exact hu i hi
  have same (z : D2.Span) (hz : f z = true) :
      z ∈ D2.spans g t (U' ∪ V) ↔ z ∈ D2.spans g t U' := by
    have h := hf z hz
    simp only [D4.enclosed,decide_eq_true_eq] at h
    have hn : ¬ (witOf g V z).isSome := by
      apply P3.not_touched.mpr
      intro i hi he
      have := hgap i hi
      obtain ⟨_,_⟩ := he
      omega
    have hd : Disjoint V (Icc z.1 z.2) := by
      refine disjoint_left.mpr fun i hi he => ?_
      have := hgap i hi
      rw [mem_Icc] at he
      omega
    exact ⟨fun h => ((P3.free_iff hg hu' hv).mp ⟨h,hd⟩).1,
      fun h => ((P3.free_iff hg hu' hv).mpr ⟨h,hn⟩).1⟩
  let l (W : Finset ℕ) := ((D2.spans g t W).filter fun z => (witOf g P z).isSome).filter f
  have sorted (W : Finset ℕ) : (D2.spans g t W).Pairwise (fun z y => z.1 < y.1) := by
    unfold D2.spans
    rw [List.pairwise_map]
    exact (D2.runStarts _).sortedLT_sort.pairwise
  have nd (W : Finset ℕ) : (l W).Nodup := ((P3.nodup_spans g t W).filter _).filter _
  have hp : (l (U' ∪ V)).Perm (l U') := by
    apply (List.perm_ext_iff_of_nodup (nd _) (nd _)).mpr
    intro z
    simp only [l,List.mem_filter]
    exact ⟨fun h => ⟨⟨(same z h.2).mp h.1.1,h.1.2⟩,h.2⟩,
      fun h => ⟨⟨(same z h.2).mpr h.1.1,h.1.2⟩,h.2⟩⟩
  unfold D2.fixedSpans
  rw [← insert_union,← insert_union]
  exact hp.eq_of_pairwise (le := fun x y => x.1 < y.1)
    (fun _ _ _ _ h₁ h₂ => (Nat.lt_asymm h₁ h₂).elim)
    (((sorted _).filter _).filter _) (((sorted _).filter _).filter _)

private theorem blockers_at (L : Plan d) (p : Par) (x : Instc d) (w : Word d x.t)
    (i : Path.Index d x.t) :
    D4.blockers (runAt L p x w i) = P3.Cut.blockers x.t (permanents x.P w) := by
  have he : (runAt L p x w i).boundary =
      (D2.beginReplay L.block.g p.R (permanents x.P w) i.1.src).boundary :=
    (perform_data _ _ _ _).2.2.1
  rw [← show D4.blockers (D2.beginReplay L.block.g p.R (permanents x.P w) i.1.src) =
    P3.Cut.blockers x.t (permanents x.P w) from P23.blockers_start _ _ _ _]
  simp only [D4.blockers,he]

private theorem carries_of_mask (hg : 1 ≤ L.block.g)
    (i k : Path.Index d x.t) (hi : i.1.Valid)
    {f : ℕ → Bool} (hmask : mask f k.1 = i.1)
    (hf : ∀ B ∈ bs, ∀ n ∈ Icc B.span.1 B.span.2, f n = true)
    {V : Finset ℕ} (hv : ∀ n ∈ V, n ≤ x.t)
    (hgap : ∀ B ∈ bs, ∀ n ∈ V, n + L.block.g < B.span.1 ∨ B.span.2 + L.block.g < n)
    (hu : D2.support p.R k.1.src = D2.support p.R i.1.src ∪ V) :
    Carries L p x w bs i k := by
  intro B hB
  let P := P3.Cut.blockers x.t (permanents x.P w)
  have hsrc : D4.restrictSource (runAt L p x w i).src B.span =
      D4.restrictSource (runAt L p x w k).src B.span := by
    rw [Slice.source_eq,Slice.source_eq,← hmask]
    exact restrict_mask (hf B hB)
  have hfix (j : Path.Index d x.t) :
      (runAt L p x w j).fixed = D2.fixedSpans L.block.g x.t P (D2.support p.R j.1.src) :=
    (perform_data _ _ _ _).2.1
  let U := D2.support p.R (D4.restrictSource (runAt L p x w k).src B.span)
  let test (z : D2.Span) := D4.enclosed B.span z && !decide (Disjoint U (Icc z.1 z.2))
  have eq : (runAt L p x w k).fixed.filter test = (runAt L p x w i).fixed.filter test := by
    rw [hfix,hfix,hu]
    exact fixed_local P B hg (P3.support_bound hi.mem) hv (hgap B hB) test
      (fun _ h => (Bool.and_eq_true _ _ |>.mp h).1)
  simp only [changeTape,span_restrict]
  simp only [D4.restrictTo,hsrc,blockers_at]
  unfold test U at eq
  rw [eq]


/-- The new branch need only exist. The exterior data, choice numbers and
ordering between distinct blocks are all unspecified. -/
def WallPath : Prop :=
  ∀ {d m : ℕ} (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par) (x : Instc d),
    OK (plan hd Q ε h).K ε p x → ∀ w : Word d x.t, x.P.live w →
    ∀ bs cs : List (D4.Block d), Separated (plan hd Q ε h) bs cs →
    OnlyWalls bs → OnlyWalls cs → bs ≠ [] → cs ≠ [] →
    ∀ (i : Gp (plan hd Q ε h) p x w bs) (j : Gp (plan hd Q ε h) p x w cs),
    let L := plan hd Q ε h
    let P := permanents x.P w
    let r := SourceCut.merge (owns bs) i.val.1 j.val.1
    ∃ q : List (Path.Choice d), ∃ ys : List (Item d),
      Route L.block.g (CA1V2J.start L p x P r.src).work q ys ∧
      mergeBlocks bs cs ∈ D4.group L.block.g (runAt L p x w (r,q)) ys [] ∧
      (∀ B ∈ bs, keys B i.val.2 = keys B q) ∧ (∀ B ∈ cs, keys B j.val.2 = keys B q)

theorem finish {g : ℕ} {a : CA2.Replay d t} {ys : List (Item d)}
    {ws : List (WWord d)} (h : bs ∈ D4.group g a ys ws) : unfinishedAny ys = false := by
  induction ys generalizing bs ws with
  | nil => rfl
  | cons y ys ih =>
    cases y with
    | ob l r att =>
      obtain ⟨s,hs,_⟩ := List.mem_map.mp h
      exact ih hs
    | wd v =>
      rw [D4.group] at h
      split at h
      · contradiction
      rename_i hv
      have hr : unfinishedAny ys = false := by
        split at h
        · rcases List.mem_append.mp h with h | h
          · obtain ⟨_,hu,_⟩ := List.mem_map.mp h
            exact ih hu
          · exact ih h
        · obtain ⟨_,hu,_⟩ := List.mem_map.mp h
          exact ih hu
      change (v.st.unfinished || unfinishedAny ys) = false
      simp [hv,hr]

set_option maxHeartbeats 220000 in
private theorem recover (hd : 2 ≤ d) (Q : Quadrature d m) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g)
    (hs : Separated L bs cs) (i : Gp L p x w bs) (j : Gp L p x w cs)
    (q : List (Path.Choice d)) (ys : List (Item d))
    (ht : Route L.block.g (CA1V2J.start L p x (permanents x.P w)
      (SourceCut.merge (owns bs) i.val.1 j.val.1).src).work q ys)
    (ha : mergeBlocks bs cs ∈ D4.group L.block.g (runAt L p x w
      (SourceCut.merge (owns bs) i.val.1 j.val.1,q)) ys []) :
    let k : Path.Index d x.t := (SourceCut.merge (owns bs) i.val.1 j.val.1,q)
    (k ∈ indices L p x (permanents x.P w) ∧
      mergeBlocks bs cs ∈ D4.group L.block.g (runAt L p x w k) (runAt L p x w k).work []) ∧
    mask (owns bs) k.1 = i.val.1 ∧ mask (SourceCut.compl (owns bs)) k.1 = j.val.1 ∧
    Carries L p x w bs i.val k ∧ Carries L p x w cs j.val k := by
  have hi := ((Path.mem_indices L p x _).mp i.property.1).1
  have hj := ((Path.mem_indices L p x _).mp j.property.1).1
  have hci := grouped_confined hd Q hr hg i
  have hcj := grouped_confined hd Q hr hg j
  have hcj' : Confined p.R (SourceCut.compl (owns bs)) j.val.1 :=
    fun n hn => right_owns hs (hcj n hn)
  have hm := support_merge hi hj hci hcj'
  have hi' := (mask_merge (owns bs) i.val.1 j.val.1).1.trans (mask_self hi hci)
  have hj' := (mask_merge (owns bs) i.val.1 j.val.1).2.trans (mask_self hj hcj')
  have hg1 : 1 ≤ L.block.g := by omega
  refine ⟨⟨(Path.mem_indices L p x _).mpr
    ⟨merge_valid hi hj hci hcj',ys,ht,finish ha⟩,?_⟩,hi',hj',?_,?_⟩
  · have he := ht.work (permanents x.P w)
    exact he.symm ▸ ha
  · refine carries_of_mask (L := L) (p := p) (x := x) (w := w) (bs := bs)
      (f := owns bs) (V := D2.support p.R j.val.1.src) hg1 i.val
      (SourceCut.merge (owns bs) i.val.1 j.val.1,q) hi hi' (fun B hB n hn => owns_iff.mpr ⟨B,hB,hn⟩)
      (P3.support_bound hj.mem) ?_ hm
    intro B hb n hn
    obtain ⟨C,hc,hn⟩ := owns_iff.mp (hcj n hn)
    have := cross hs hb hc
    rw [mem_Icc] at hn
    omega
  · rw [union_comm] at hm
    refine carries_of_mask (L := L) (p := p) (x := x) (w := w) (bs := cs)
      (f := SourceCut.compl (owns bs)) (V := D2.support p.R i.val.1.src) hg1 j.val
      (SourceCut.merge (owns bs) i.val.1 j.val.1,q) hj hj'
      (fun C hC n hn => right_owns hs (owns_iff.mpr ⟨C,hC,hn⟩)) (P3.support_bound hi.mem) ?_ hm
    intro C hc n hn
    obtain ⟨B,hb,hn⟩ := owns_iff.mp (hci n hn)
    have := cross hs hb hc
    rw [mem_Icc] at hn
    omega

theorem pureJoin_of_path (hpath : WallPath) : PureJoin := by
  intro d m hd Q ε h p x hx w hw bs cs hs hb hc hbn hcn
  let L := plan hd Q ε h
  have hg : 2 ≤ L.block.g := le_trans (by decide : 2 ≤ 6) (le_max_left _ _)
  have one (z : Gp L p x w bs × Gp L p x w cs) :
      ∃ k : Gp L p x w (mergeBlocks bs cs),
      mask (owns bs) k.val.1 = z.1.val.1 ∧ mask (SourceCut.compl (owns bs)) k.val.1 = z.2.val.1 ∧
      (∀ B ∈ bs, keys B z.1.val.2 = keys B k.val.2) ∧
      (∀ B ∈ cs, keys B z.2.val.2 = keys B k.val.2) ∧
      Carries L p x w bs z.1.val k.val ∧ Carries L p x w cs z.2.val k.val := by
    obtain ⟨q,ys,ht,ha,hi,hj⟩ := hpath hd Q ε h p x hx w hw bs cs hs hb hc hbn hcn z.1 z.2
    obtain ⟨hk,h1,h2,he⟩ := recover hd Q hx.1 hg hs z.1 z.2 q ys ht ha
    exact ⟨⟨_,hk⟩,h1,h2,hi,hj,he⟩
  choose F h1 h2 h3 h4 hcarries using one
  refine ⟨F,fun a b he => ?_,hcarries⟩
  apply Prod.ext
  · apply grouped_ext hd Q hx.1 hg
    · rw [← h1 a,← h1 b,he]
    · intro B hB
      rw [h3 a B hB,h3 b B hB,he]
  · apply grouped_ext hd Q hx.1 hg
    · rw [← h2 a,← h2 b,he]
    · intro B hB
      rw [h4 a B hB,h4 b B hB,he]

end CritFPTAS.CA1V2J.P22.K.A22.Back
end
