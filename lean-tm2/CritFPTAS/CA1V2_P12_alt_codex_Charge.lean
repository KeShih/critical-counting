import CritFPTAS.CA1V2I
import CritFPTAS.CA1V2_P12_Route

/-! # P12. A finite alphabet at the charged positions of a source

One raw bit can support an arbitrary subset of switches at the next departure.
Long intervals need one opening flag at their start, since they are disjoint.
Each selected priority label gets a separate letter, including the centered flag.
-/

noncomputable section
namespace CritFPTAS.CA1V2J.P12.altCodex
open Finset AH ReadoutAsm CA2 SC.Phi SC.Words P3 P3.Cut P21.Path D2
set_option maxHeartbeats 900000
set_option maxRecDepth 4096

variable {d t g R i : ℕ} {r s : Recipe d t} {z : D2.Span}

abbrev ArmLetter := Option (Bool ⊕ Ends)
abbrev BitLetter (d : ℕ) := Bool × Bool × ArmLetter × (Fin (d-1) → Bool)
abbrev Letter (d : ℕ) := BitLetter d ⊕ (Fin (d-1) × Bool × Bool)
abbrev Located (d : ℕ) := ℕ × Letter d

def armLetter (a : Option ℕ) (e : Ends) : ArmLetter :=
  match a with
  | none | some 0 => none
  | some 1 => some (.inl e.2)
  | some (_ + 2) => some (.inr e)

def bitLetter (r : Recipe d t) (i : ℕ) : BitLetter d :=
  (decide (∃ k : Fin t, k.val = i ∧ r.arm k = some 0),
   decide (∃ k, r.arm k = some (i+2)),
   if h : i+1 < t then armLetter (r.arm ⟨i+1,h⟩) (r.ends ⟨i+1,h⟩) else none,
   fun j => decide (∃ k : Fin t, k.val = i+1 ∧ (r.side k j).1 = true))

private theorem arm_need {k : Fin t} (h : i ∈ armNeed k.val (r.ends k) (r.arm k)) :
    i ∈ r.src.need :=
  mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨k,mem_univ _,h⟩))

private theorem bit_mem (hr : 1 ≤ R) (h : i+1 ∈ r.src.need) :
    i+R ∈ D2.raw R r.src :=
  mem_biUnion.mpr ⟨_,h,mem_Ico.mpr ⟨by omega,by omega⟩⟩

private theorem bit_empty (hv : r.Valid) (hr : 1 ≤ R) (hn : i+R ∉ D2.raw R r.src) :
    bitLetter r i = (false,false,none,fun _ => false) := by
  have h := mt (bit_mem (r:=r) (i:=i) hr) hn
  unfold bitLetter
  refine Prod.ext ?_ (Prod.ext ?_ (Prod.ext ?_ ?_))
  · apply decide_eq_false
    rintro ⟨k,rfl,hk⟩
    exact h (arm_need (k:=k) (by simp [hk,armNeed]))
  · apply decide_eq_false
    rintro ⟨k,hk⟩
    have hl := long_valid hv.mem k (r := i) hk
    exact h (arm_need (k:=k) (by simp [hk,armNeed,hl]))
  · dsimp only
    split
    · rename_i hi
      let k : Fin t := ⟨i+1,hi⟩
      change armLetter (r.arm k) (r.ends k) = none
      rcases hk : r.arm k with _ | (_|_|a)
      · rfl
      · rfl
      · exact (h (arm_need (k:=k) (by simp [k,hk,armNeed]))).elim
      · have hl : a < k.val := long_valid hv.mem k (r:=a) hk
        exact (h (arm_need (k:=k) (by rw [hk,armNeed]
                                      exact mem_union_left _ (mem_union_left _
                                        (mem_Ioc.mpr ⟨hl,le_rfl⟩))))).elim
    · rfl
  · funext j
    apply decide_eq_false
    rintro ⟨k,hk,hj⟩
    apply h
    exact mem_union_right _ (mem_biUnion.mpr ⟨k,mem_univ _,by
      rw [sideNeed,if_pos (show ∃ a, (r.side k a).1 = true from ⟨j,hj⟩)]
      exact mem_singleton.mpr hk.symm⟩)

private lemma match_long (hv : r.Valid) (hw : s.Valid)
    (he : ∀ n, bitLetter r n = bitLetter s n)
    {k : Fin t} {a b : ℕ} (hk : r.arm k = some (a+2)) (hk' : s.arm k = some (b+2)) :
    b ≤ a := by
  have hb := long_valid hw.mem k (r:=b) hk'
  have hy : (bitLetter r b).2.1 = true := by
    rw [he]
    exact decide_eq_true (show ∃ j, s.arm j = some (b+2) from ⟨k,hk'⟩)
  obtain ⟨j,hj⟩ := (of_decide_eq_true hy : ∃ j, r.arm j = some (b+2))
  have hi : isLong (r.arm k) = true := by rw [hk]; rfl
  have hm : isLong (r.arm j) = true := by rw [hj]; rfl
  rcases lt_trichotomy k j with h|rfl|h
  · have hh := hv.long k j h hi hm
    simp [hj] at hh
    omega
  · rw [hk] at hj
    simp at hj
    omega
  · have hh := hv.long j k h hm hi
    simp [hk] at hh
    have := long_valid hv.mem j (r:=b) hj
    omega

private theorem arms_eq (hv : r.Valid) (hw : s.Valid)
    (hr0 : 0 ∉ support R r.src) (hs0 : 0 ∉ support R s.src)
    (he : ∀ n, bitLetter r n = bitLetter s n) (k : Fin t) :
    r.arm k = s.arm k ∧ r.ends k = s.ends k := by
  have h₀ := congrArg Prod.fst (he k.val)
  simp only [bitLetter,Fin.val_inj,exists_eq_left,decide_eq_decide] at h₀
  have ha := hv.flags k
  have hb := hw.flags k
  have hc : armLetter (r.arm k) (r.ends k) = armLetter (s.arm k) (s.ends k) := by
    by_cases hk : k.val = 0
    · have hr : r.arm k = none := by
        by_contra h
        exact hr0 (hk ▸ used_mem hv.mem k (.inl h))
      have hs : s.arm k = none := by
        by_contra h
        exact hs0 (hk ▸ used_mem hw.mem k (.inl h))
      simp [hr,hs,armLetter]
    have hk' : k.val - 1 + 1 = k.val := by omega
    have hh := congrArg (fun v : BitLetter d => v.2.2.1) (he (k.val-1))
    simpa [bitLetter,hk',k.isLt] using hh
  rcases hk : r.arm k with _|(_|_|a) <;> rcases hj : s.arm k with _|(_|_|b) <;>
    simp [hk,hj,armLetter,endOpts] at ha hb h₀ hc ⊢
  · exact ha.trans hb.symm
  · exact ha.trans hb.symm
  · rcases ha with ha|ha <;> rcases hb with hb|hb <;> simp_all
  · exact ⟨Nat.le_antisymm (match_long hw hv (fun i => (he i).symm) hj hk)
      (match_long hv hw he hk hj),hc⟩


private def axisLetters (r : Recipe d t) (z : D2.Span) (b : Bool) : List (Located d) :=
  ((univ.filter fun k : Fin t => k.val ∈ Icc z.1 z.2).toList).flatMap fun k =>
    (axisLabels (r.side k) b).toList.map fun j =>
      (k.val,.inr (j,b,decide (k ∈ r.cen)))

/-- Equal coordinates do not coalesce. Each letter accounts for one degree. -/
def charges (R : ℕ) (r : Recipe d t) (z : D2.Span) : List (Located d) :=
  let bits : List (Located d) :=
    ((D2.raw R r.src).filter fun q => q-R ∈ Icc z.1 z.2).toList.map fun q =>
      (q-R,.inl (bitLetter r (q-R)))
  (bits ++ axisLetters r z false ++ axisLetters r z true).mergeSort
    (fun a b => decide (a.1 ≤ b.1))

theorem charges_length (R : ℕ) (r : Recipe d t) (z : D2.Span) :
    (charges R r z).length = (freeWord R r.src z).deg := by
  simp [charges,axisLetters,List.length_flatMap,freeWord,degreeAt,add_assoc]

theorem charges_sorted (R : ℕ) (r : Recipe d t) (z : D2.Span) :
    (charges R r z).Pairwise (fun a b => a.1 ≤ b.1) := by
  unfold charges
  exact (List.pairwise_mergeSort (le := fun a b : Located d => decide (a.1 ≤ b.1))
    (fun a b c h k => decide_eq_true ((of_decide_eq_true h).trans (of_decide_eq_true k)))
    (fun a b => by simp [le_total]) _).imp (fun h => of_decide_eq_true h)

theorem bit_charge {c : BitLetter d} :
    (i,Sum.inl c) ∈ charges R r z ↔
      i ∈ Icc z.1 z.2 ∧ c = bitLetter r i ∧ ∃ q ∈ D2.raw R r.src, q-R = i := by
  simp only [charges,List.mem_mergeSort,List.mem_append,List.mem_map,axisLetters,
    List.mem_flatMap,Finset.mem_toList,mem_filter,Prod.mk.injEq,Sum.inl.injEq,
    reduceCtorEq,and_false,exists_false,or_false]
  constructor
  · rintro ⟨q,⟨hq,h⟩,rfl,rfl⟩
    exact ⟨h,rfl,q,hq,rfl⟩
  · rintro ⟨h,rfl,q,hq,rfl⟩
    exact ⟨q,⟨hq,h⟩,rfl,rfl⟩

theorem axis_charge {k : Fin t} {j : Fin (d-1)} {a b : Bool} :
    (k.val,Sum.inr (j,b,a)) ∈ charges R r z ↔
      k.val ∈ Icc z.1 z.2 ∧ (r.side k j).2 = some b ∧ decide (k ∈ r.cen) = a := by
  cases b <;> simp [charges,axisLetters,axisLabels,Fin.val_inj,and_assoc]

theorem charges_inside {v : Located d} (h : v ∈ charges R r z) : v.1 ∈ Icc z.1 z.2 := by
  simp only [charges,List.mem_mergeSort,List.mem_append,List.mem_map,axisLetters,
    List.mem_flatMap,Finset.mem_toList,mem_filter] at h
  rcases h with (⟨q,⟨_,h⟩,rfl⟩|⟨k,⟨_,h⟩,j,_,rfl⟩)|⟨k,⟨_,h⟩,j,_,rfl⟩ <;> exact h

private theorem has_bit (hr : 1 ≤ R) (h : i+1 ∈ r.src.need) (hi : i ∈ Icc z.1 z.2) :
    (i,Sum.inl (bitLetter r i)) ∈ charges R r z :=
  bit_charge.mpr ⟨hi,rfl,i+R,bit_mem hr h,by omega⟩


def Covers (R : ℕ) (r : Recipe d t) (Z : List D2.Span) : Prop :=
  ∀ i ∈ support R r.src, ∃ z ∈ Z, i ∈ Icc z.1 z.2

variable {Z Y : List D2.Span}

private theorem raw_site {q : ℕ} (hq : q ∈ D2.raw R r.src) :
    q-R ∈ support R r.src :=
  mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨q,hq,rfl⟩)))

private lemma bit_read (hr : 1 ≤ R) (hv : r.Valid) (hz : Covers R r Z)
    (he : Z.flatMap (charges R r) = Y.flatMap (charges R s)) (i : ℕ) :
    bitLetter r i = bitLetter s i ∨ bitLetter r i = (false,false,none,fun _ => false) := by
  by_cases hn : i+R ∈ D2.raw R r.src
  · left
    have hu := raw_site hn
    rw [Nat.add_sub_cancel] at hu
    obtain ⟨z,hz',hi⟩ := hz _ hu
    have hh : (i,Sum.inl (bitLetter r i)) ∈ Y.flatMap (charges R s) := by
      rw [← he]
      exact List.mem_flatMap.mpr ⟨z,hz',bit_charge.mpr ⟨hi,rfl,i+R,hn,by omega⟩⟩
    obtain ⟨y,_,hy⟩ := List.mem_flatMap.mp hh
    exact (bit_charge.mp hy).2.1
  · exact .inr (bit_empty hv hr hn)

private lemma axis_read (hz : Covers R r Z)
    (he : Z.flatMap (charges R r) = Y.flatMap (charges R s))
    {k : Fin t} {j : Fin (d-1)} {b : Bool} (hj : (r.side k j).2 = some b) :
    (s.side k j).2 = some b ∧ decide (k ∈ s.cen) = decide (k ∈ r.cen) := by
  have hu : k.val ∈ support R r.src :=
    Recipe.side_site ⟨j,mem_filter.mpr ⟨mem_univ _,by simp [selected,hj]⟩⟩
  obtain ⟨z,hz',hi⟩ := hz _ hu
  have hh : (k.val,Sum.inr (j,b,decide (k ∈ r.cen))) ∈ Y.flatMap (charges R s) := by
    rw [← he]
    exact List.mem_flatMap.mpr ⟨z,hz',axis_charge.mpr ⟨hi,hj,rfl⟩⟩
  obtain ⟨y,_,hy⟩ := List.mem_flatMap.mp hh
  exact (axis_charge.mp hy).2

private lemma flag_read (hr0 : 0 ∉ support R r.src)
    (he : ∀ n, bitLetter r n = bitLetter s n)
    {k : Fin t} {j : Fin (d-1)} (hj : (r.side k j).1 = true) :
    (s.side k j).1 = true := by
  have hk : k.val ≠ 0 := by
    intro h
    apply hr0
    rw [← h]
    exact Recipe.side_site ⟨j,mem_filter.mpr ⟨mem_univ _,by simp [selected,hj]⟩⟩
  have hm := congrArg (fun v : BitLetter d => v.2.2.2 j) (he (k.val-1))
  simp [bitLetter,show k.val - 1 + 1 = k.val by omega,Fin.val_inj,hj] at hm
  exact hm

private lemma center_read (hv : r.Valid) (hz : Covers R r Z)
    (he : Z.flatMap (charges R r) = Y.flatMap (charges R s)) : r.cen ⊆ s.cen := by
  intro k hk
  obtain ⟨j,hj⟩ := (mem_filter.mp (hv.center hk)).2
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp hj
  exact of_decide_eq_true ((axis_read hz he hb).2.trans (decide_eq_true hk))

private theorem unpinned (hr0 : 0 ∉ support R r.src) : r.pin = false := by
  by_contra! hp
  exact hr0 (mem_union_left _ (mem_union_left _ (mem_union_left _
    (by simp [D2.optional,Recipe.src,source,hp]))))

/-- Recovery does not require any choices at idle departures. -/
theorem recipe_of_charges (hr : 1 ≤ R) (hv : r.Valid) (hw : s.Valid)
    (hr0 : 0 ∉ support R r.src) (hs0 : 0 ∉ support R s.src)
    (hz : Covers R r Z) (hy : Covers R s Y)
    (he : Z.flatMap (charges R r) = Y.flatMap (charges R s)) : r = s := by
  have hb : ∀ i, bitLetter r i = bitLetter s i := by
    intro i
    rcases bit_read hr hv hz he i with h|h
    · exact h
    rcases bit_read hr hw hy he.symm i with h'|h'
    · exact h'.symm
    · exact h.trans h'.symm
  have hp := (unpinned hr0).trans (unpinned hs0).symm
  have ha : r.arm = s.arm := funext fun k => (arms_eq hv hw hr0 hs0 hb k).1
  have hf : r.ends = s.ends := funext fun k => (arms_eq hv hw hr0 hs0 hb k).2
  have hc := Subset.antisymm (center_read hv hz he) (center_read hw hy he.symm)
  have hx : r.side = s.side := by
    funext k j
    refine Prod.ext (Bool.eq_iff_iff.mpr ⟨flag_read hr0 hb,flag_read hs0 (fun i => (hb i).symm)⟩) ?_
    rcases hj : (r.side k j).2 with _|b
    · rcases hk : (s.side k j).2 with _|b
      · rfl
      · exact hj.symm.trans (axis_read hy he.symm hk).1
    · exact (axis_read hz he hj).1.symm
  cases r
  cases s
  simp_all only


/-! The two sentinels do not contribute letters. -/

def guards (t : ℕ) : Finset ℕ := insert 0 (insert t ∅)
def Free (g R : ℕ) (r : Recipe d t) (z : D2.Span) : Prop :=
  Interval g t (support R r.src ∪ guards t) z ∧ Disjoint (guards t) (Icc z.1 z.2)

private theorem below (hv : r.Valid) : ∀ i ∈ support R r.src ∪ guards t, i ≤ t :=
  fun i hi => (mem_union.mp hi).elim (support_bound hv.mem _) (by simp [guards]; omega)

private theorem near_charge (hr : 1 ≤ R) (hg : 1 ≤ g) (hv : r.Valid)
    (hz : Free g R r z) (hi : i ∈ Icc z.1 z.2) (hs : i ∈ support R r.src) :
    ∃ u ∈ charges R r z, u.1 ≤ i ∧ i ≤ u.1+1 := by
  have h0 : i ≠ 0 := fun h => disjoint_left.mp hz.2 (by simp [guards,h]) hi
  have pay (n : ℕ) (hn : n ∈ r.src.need) (h₁ : i ≤ n) (h₂ : n ≤ i+1) :
      ∃ u ∈ charges R r z, u.1 ≤ i ∧ i ≤ u.1+1 := by
    have hh : n-1+1 = n := by omega
    have he : n-1+1 ∈ r.src.need := hh.symm ▸ hn
    have hm := raw_site (bit_mem hr he)
    rw [Nat.add_sub_cancel] at hm
    have hi' := mem_Icc.mp hi
    have ha := hz.1.gap (below hv) (mem_union_left (guards t) hm) ⟨by omega,by omega⟩
    exact ⟨_,has_bit hr he ha,by dsimp; omega,by dsimp; omega⟩
  simp only [support,mem_union,mem_biUnion,mem_univ,true_and,mem_image] at hs
  rcases hs with ((hs|⟨q,hq,rfl⟩)|⟨k,hk⟩)|⟨k,hk⟩
  · unfold D2.optional at hs
    split at hs <;> simp_all only [mem_singleton,notMem_empty]
  · exact ⟨_,bit_charge.mpr ⟨hi,rfl,q,hq,rfl⟩,le_rfl,Nat.le_succ _⟩
  · change i ∈ armSites k.val (r.arm k) at hk
    rcases ha : r.arm k with _ | (_ | _ | a) <;> simp [ha,armSites] at hk
    · apply pay (k.val+1) (arm_need (k:=k) (by simp [ha,armNeed])) <;> omega
    · apply pay k.val (arm_need (k:=k) (by simp [ha,armNeed])) <;> omega
    · have hl := long_valid hv.mem k (r:=a) ha
      by_cases hi' : i = k.val
      · apply pay k.val (arm_need (k:=k) (by simp [ha,armNeed,hl])) <;> omega
      apply pay (i+1) _ (by omega) le_rfl
      exact arm_need (k:=k) (by rw [ha,armNeed]
                                exact mem_union_left _ (mem_union_left _
                                  (mem_Ioc.mpr ⟨by omega,by omega⟩)))
  · rw [Recipe.row_src] at hk
    split at hk
    · rename_i h
      obtain ⟨j,hj⟩ := h
      obtain rfl := mem_singleton.mp hk
      rcases he : (r.side k j).2 with _|b
      · have hu : (r.side k j).1 = true := by
          simpa [selected,he] using (mem_filter.mp hj).2
        apply pay k.val _ le_rfl (Nat.le_succ _)
        exact mem_union_right _ (mem_biUnion.mpr ⟨k,mem_univ _,by
          rw [sideNeed,if_pos (show ∃ a, (r.side k a).1 = true from ⟨j,hu⟩)]
          exact mem_singleton_self _⟩)
      · exact ⟨_,axis_charge.mpr ⟨hi,he,rfl⟩,le_rfl,Nat.le_succ _⟩
    · contradiction

/-- A gap between successive letters is bounded by g+2, including any
one-site shift of a switch to the previous departure. -/
private theorem covered (hr : 1 ≤ R) (hg : 1 ≤ g) (hv : r.Valid)
    (hz : Free g R r z) (hi : i ∈ Icc z.1 z.2) :
    ∃ u ∈ charges R r z, u.1 ≤ i ∧ i ≤ u.1+g+1 := by
  obtain ⟨a,ha,b,_,h₁,h₂,h₃⟩ := (mem_filter.mp (hz.1.fill hi)).2
  have h := mem_Icc.mp hi
  have haz := hz.1.gap (below hv) ha ⟨by omega,by omega⟩
  obtain ⟨u,hu,h₄,h₅⟩ := near_charge hr hg hv hz haz
    ((mem_union.mp ha).resolve_right (fun hm => disjoint_left.mp hz.2 hm haz))
  exact ⟨u,hu,by omega,by omega⟩

def Dense (g e : ℕ) (u : Located d) : List (Located d) → Prop
  | [] => u.1 ≤ e ∧ e ≤ u.1+1
  | v::vs => (u.1 ≤ v.1 ∧ v.1 ≤ u.1+g+2) ∧ Dense g e v vs

private theorem dense_of_cover {e : ℕ} {u : Located d} {us : List (Located d)}
    (ho : (u::us).Pairwise (fun a b => a.1 ≤ b.1))
    (he : ∀ v ∈ u::us, v.1 ≤ e)
    (ht : ∃ v ∈ u::us, e ≤ v.1+1)
    (hc : ∀ i, u.1 < i → i ≤ e → ∃ v ∈ u::us, v.1 ≤ i ∧ i ≤ v.1+g+1) :
    Dense g e u us := by
  induction us generalizing u with
  | nil =>
    obtain ⟨v,hv,h⟩ := ht
    exact ⟨he _ List.mem_cons_self,List.mem_singleton.mp hv ▸ h⟩
  | cons v vs ih =>
    obtain ⟨h,ho⟩ := List.pairwise_cons.mp ho
    have hv := h _ List.mem_cons_self
    refine ⟨⟨hv,?_⟩,ih ho (fun a ha => he a (List.mem_cons_of_mem _ ha)) ?_ ?_⟩
    · by_contra! hn
      have hv' := he v (by simp)
      obtain ⟨a,ha,h₁,h₂⟩ := hc (v.1-1) (by omega) (by omega)
      rcases List.mem_cons.mp ha with rfl|ha
      · omega
      rcases List.mem_cons.mp ha with rfl|ha
      · omega
      have := (List.pairwise_cons.mp ho).1 _ ha
      omega
    · obtain ⟨a,ha,h⟩ := ht
      rcases List.mem_cons.mp ha with rfl|ha
      · exact ⟨v,List.mem_cons_self,by omega⟩
      · exact ⟨_,ha,h⟩
    · intro i hi hi'
      obtain ⟨a,ha,h₁,h₂⟩ := hc i (by omega) hi'
      rcases List.mem_cons.mp ha with rfl|ha
      · exact ⟨v,List.mem_cons_self,by omega,by omega⟩
      · exact ⟨_,ha,h₁,h₂⟩

theorem charges_dense (hr : 1 ≤ R) (hg : 1 ≤ g) (hv : r.Valid) (hz : Free g R r z) :
    ∃ u us, charges R r z = u::us ∧ u.1 = z.1 ∧ Dense g z.2 u us := by
  obtain ⟨u,hu,h₁,_⟩ := covered hr hg hv hz (mem_Icc.mpr ⟨le_rfl,hz.1.ord⟩)
  have hi : z.2 ∈ Icc z.1 z.2 := mem_Icc.mpr ⟨hz.1.ord,le_rfl⟩
  obtain ⟨v,hv',_,h₂⟩ := near_charge hr hg hv hz hi
    ((mem_union.mp (hz.1.ends (below hv)).2).resolve_right
      fun h => disjoint_left.mp hz.2 h hi)
  have ho := charges_sorted R r z
  rcases h : charges R r z with _|⟨a,as⟩
  · rw [h] at hu; contradiction
  rw [h] at hu ho hv'
  have h₃ := (mem_Icc.mp (charges_inside (show a ∈ charges R r z by simp [h]))).1
  have h₄ : a.1 = z.1 := by
    rcases List.mem_cons.mp hu with rfl|hu
    · omega
    · have := (List.pairwise_cons.mp ho).1 u hu
      omega
  refine ⟨a,as,rfl,h₄,dense_of_cover ho ?_ ⟨v,hv',h₂⟩ ?_⟩
  · intro b hb
    rw [← h] at hb
    exact (mem_Icc.mp (charges_inside hb)).2
  · intro i hi hi'
    rw [← h]
    exact covered hr hg hv hz (mem_Icc.mpr ⟨by omega,hi'⟩)


/-! Last letters carry the possible one-step extension, the mark, and the
initial U1 side name. All other letters carry an internal relative gap. -/

abbrev Tag (d : ℕ) := Bool × Option (Fin (d-1))
abbrev Step (d g : ℕ) := Letter d × ((Bool × Tag d) ⊕ Fin (g+3))

def tagOf (w : WWord d) : Tag d :=
  (w.mrk, match w.st with | .U1 x => some x.lab | _ => none)

def encode (g e : ℕ) (a : Tag d) (u : Located d) : List (Located d) → List (Step d g)
  | [] => [(u.2,.inl (decide (u.1 < e),a))]
  | v::vs => (u.2,.inr ⟨(v.1-u.1) % (g+3),Nat.mod_lt _ (by omega)⟩) :: encode g e a v vs

def rel (i : ℕ) (u : Located d) : Located d := (u.1-i,u.2)

private theorem read_encode {e f i j : ℕ} {a b : Tag d} {u v : Located d}
    {us vs : List (Located d)} {xs ys : List (Step d g)}
    (hu : Dense g e u us) (hv : Dense g f v vs)
    (hi : i ≤ u.1) (hj : j ≤ v.1) (h : u.1-i = v.1-j)
    (he : encode g e a u us ++ xs = encode g f b v vs ++ ys) :
    e-i = f-j ∧ a = b ∧ (u::us).map (rel i) = (v::vs).map (rel j) ∧ xs = ys := by
  induction us generalizing u v vs with
  | nil =>
    cases vs with
    | nil =>
      simp only [encode,List.cons_append,List.nil_append,List.cons.injEq,Prod.mk.injEq,
        Sum.inl.injEq,decide_eq_decide] at he
      obtain ⟨⟨huv,hh,hab⟩,hxy⟩ := he
      rw [Dense] at hu hv
      exact ⟨by omega,hab,by simp [rel,huv,h],hxy⟩
    | cons => simp [encode] at he
  | cons u' us ih =>
    cases vs with
    | nil => simp [encode] at he
    | cons v' vs =>
      obtain ⟨⟨h₁,h₂⟩,hu'⟩ := hu
      obtain ⟨⟨h₃,h₄⟩,hv'⟩ := hv
      simp only [encode,List.cons_append,List.cons.injEq,Prod.mk.injEq,Sum.inr.injEq,
        Fin.mk.injEq,Nat.mod_eq_of_lt (show u'.1-u.1 < g+3 by omega),
        Nat.mod_eq_of_lt (show v'.1-v.1 < g+3 by omega)] at he
      obtain ⟨⟨huv,hd⟩,he⟩ := he
      obtain ⟨hef,hab,hm,hxy⟩ := ih hu' hv' (by omega) (by omega) (by omega) he
      exact ⟨hef,hab,congrArg₂ List.cons (by simp [rel,h,huv]) hm,hxy⟩

def localCode (g R : ℕ) (r : Recipe d t) (z : D2.Span) : List (Step d g) :=
  match charges R r z with
  | [] => []
  | u::us => encode g z.2 (tagOf (freeWord R r.src z)) u us

private theorem read_local {y : D2.Span} {xs ys : List (Step d g)}
    (hr : 1 ≤ R) (hg : 1 ≤ g) (hv : r.Valid) (hw : s.Valid)
    (hz : Free g R r z) (hy : Free g R s y)
    (he : localCode g R r z ++ xs = localCode g R s y ++ ys) :
    Item.shape (.wd (freeWord R r.src z)) = Item.shape (.wd (freeWord R s.src y)) ∧
    (z.1 = y.1 → charges R r z = charges R s y) ∧ xs = ys := by
  obtain ⟨u,us,hu,hi,h₁⟩ := charges_dense hr hg hv hz
  obtain ⟨v,vs,ht,hj,h₂⟩ := charges_dense hr hg hw hy
  unfold localCode at he
  rw [hu,ht] at he
  obtain ⟨hef,hab,hm,hxy⟩ := read_encode h₁ h₂ hi.ge hj.ge (by simp [hi,hj]) he
  have hdeg := congrArg List.length hm
  rw [List.length_map,List.length_map,←hu,←ht,charges_length,charges_length] at hdeg
  refine ⟨?_,?_,hxy⟩
  · have hm := congrArg Prod.fst hab
    have hn := congrArg Prod.snd hab
    exact congrArg Sum.inr (Prod.ext hef (Prod.ext hm (Prod.ext hdeg hn)))
  · intro h
    have restore (r : Recipe d t) (z : D2.Span) :
        ((charges R r z).map (rel z.1)).map (fun q => (z.1 + q.1,q.2)) = charges R r z := by
      rw [List.map_map]
      apply List.map_congr_left (g:=id) (l:=charges R r z) _ |>.trans (List.map_id _)
      intro q hq
      exact Prod.ext (Nat.add_sub_of_le (mem_Icc.mp (charges_inside hq)).1) rfl
    rw [← hu,← ht] at hm
    have ha := restore r z
    rw [hm,h] at ha
    exact ha.symm.trans (restore s y)


private theorem local_nonempty (hr : 1 ≤ R) (hg : 1 ≤ g) (hv : r.Valid)
    (hz : Free g R r z) : localCode g R r z ≠ [] := by
  obtain ⟨u,us,hu,_⟩ := charges_dense hr hg hv hz
  unfold localCode
  rw [hu]
  cases us <;> simp [encode]

private theorem read_many (hr : 1 ≤ R) (hg : 1 ≤ g) (hv : r.Valid) (hw : s.Valid)
    (hz : ∀ z ∈ Z, Free g R r z) (hy : ∀ y ∈ Y, Free g R s y)
    (he : Z.flatMap (localCode g R r) = Y.flatMap (localCode g R s)) :
    (Z.map fun z => Item.shape (.wd (freeWord R r.src z))) =
      (Y.map fun y => Item.shape (.wd (freeWord R s.src y))) ∧
    (Z.map Prod.fst = Y.map Prod.fst →
      Z.flatMap (charges R r) = Y.flatMap (charges R s)) := by
  induction Z generalizing Y with
  | nil =>
    cases Y with
    | nil => simp
    | cons y ys => simp [local_nonempty hr hg hw (hy y List.mem_cons_self)] at he
  | cons z zs ih =>
    cases Y with
    | nil => simp [local_nonempty hr hg hv (hz z List.mem_cons_self)] at he
    | cons y ys =>
      rw [List.flatMap_cons,List.flatMap_cons (x:=y)] at he
      obtain ⟨h,h',he⟩ := read_local hr hg hv hw (hz z List.mem_cons_self)
        (hy y List.mem_cons_self) he
      obtain ⟨ha,hb⟩ := ih (fun _ hu => hz _ (List.mem_cons_of_mem _ hu))
        (fun _ hu => hy _ (List.mem_cons_of_mem _ hu)) he
      refine ⟨congrArg₂ List.cons h ha,fun hl => ?_⟩
      obtain ⟨h₁,h₂⟩ := List.cons.inj hl
      exact congrArg₂ List.append (h' h₁) (hb h₂)

def Interior (g R : ℕ) (r : Recipe d t) : Prop :=
  ∀ i ∈ support R r.src, g < i ∧ i+g < t

def cells (g R : ℕ) (r : Recipe d t) :=
  (spans g t (support R r.src ∪ guards t)).tail.dropLast

def tape (g R : ℕ) (r : Recipe d t) : List (Step d g) :=
  (cells g R r).flatMap (localCode g R r)

private theorem edges (hg : 1 ≤ g) (ht : g+1 < t) (hv : r.Valid) (h : Interior g R r) :
    spans g t (support R r.src ∪ guards t) = (0,0)::(cells g R r ++ [(t,t)]) := by
  let U := support R r.src ∪ guards t
  have sep := spans_separated (below hv (R:=R)) g
  have em (j) (hj : j ∈ U) : j = 0 ∨ j = t ∨ g < j ∧ j+g < t := by
    rcases mem_union.mp hj with hj|hj
    · exact .inr (.inr (h j hj))
    · simp [guards] at hj
      omega
  have no (j) (hj : j = 1 ∨ j = t-1) (hc : j ∈ closeSet g t U) : False := by
    obtain ⟨a,ha,b,hb,h₁,h₂,h₃⟩ := (mem_filter.mp hc).2
    have := em a ha
    have := em b hb
    omega
  have inc (j) (hj : j ∈ guards t) : j ∈ closeSet g t U := by
    have hu : j ∈ U := mem_union_right _ hj
    have := below hv j hu
    exact mem_filter.mpr ⟨mem_range.mpr (by omega),j,hu,j,hu,le_rfl,le_rfl,by omega⟩
  have h0 : (0,0) ∈ spans g t U := mem_spans.mpr
    ⟨le_rfl,by simpa using inc 0 (by simp [guards]),.inl rfl,no 1 (.inl rfl)⟩
  have h1 : (t,t) ∈ spans g t U := mem_spans.mpr
    ⟨le_rfl,by simpa using inc t (by simp [guards]),.inr (no _ (.inr rfl)),
      fun hc => (lt_irrefl _ (mem_range.mp (mem_filter.mp hc).1))⟩
  obtain ⟨l,u,he⟩ := List.append_of_mem h0
  change (spans g t U).Pairwise _ at sep
  rw [he] at h1 sep
  have hl : l = [] := by
    cases l with
    | nil => rfl
    | cons a l =>
      have hh : a.2+g < 0 := (List.pairwise_cons.mp sep).1 (0,0) (by simp)
      omega
  subst l
  simp only [List.nil_append] at h1 sep he
  have ht' : (t,t) ∈ u :=
    (List.mem_cons.mp h1).resolve_left (by simp; omega)
  obtain ⟨w,l,hl⟩ := List.append_of_mem ht'
  subst u
  have hl' : l = [] := by
    cases l with
    | nil => rfl
    | cons a l =>
      have ha : a ∈ spans g t U := by rw [he]; simp
      have hb := mem_spans.mp ha
      have hh : t+g < a.1 :=
        (List.pairwise_cons.mp (List.pairwise_append.mp (List.pairwise_cons.mp sep).2).2.1).1
          a List.mem_cons_self
      have := hb.le
      have := hb.ord
      omega
  subst l
  unfold cells
  change spans g t U = (0,0)::((spans g t U).tail.dropLast ++ [(t,t)])
  rw [he,List.tail_cons,List.dropLast_concat]

theorem cells_free (hg : 1 ≤ g) (ht : g+1 < t) (hv : r.Valid) (h : Interior g R r) :
    ∀ z ∈ cells g R r, Free g R r z := by
  have sep := spans_separated (below hv (R:=R)) g
  rw [edges hg ht hv h] at sep
  obtain ⟨h₁,h₂⟩ := List.pairwise_cons.mp sep
  intro z hz
  have ha : 0+g < z.1 := h₁ z (by simp [hz])
  have hb : z.2+g < t := (List.pairwise_append.mp h₂).2.2 z hz (t,t) List.mem_cons_self
  refine ⟨mem_spans.mp (by rw [edges hg ht hv h]; simp [hz]),disjoint_left.mpr ?_⟩
  intro i hi hm
  simp [guards] at hi
  have := mem_Icc.mp hm
  omega

theorem cells_cover (hg : 1 ≤ g) (ht : g+1 < t) (hv : r.Valid) (h : Interior g R r) :
    Covers R r (cells g R r) := by
  intro i hi
  have := h i hi
  have hu : i ∈ support R r.src ∪ guards t := mem_union_left _ hi
  obtain ⟨z,hz,hz'⟩ := exists_interval (g:=g) (t:=t) (i:=i)
    (mem_filter.mpr ⟨mem_range.mpr (by omega),i,hu,i,hu,le_rfl,le_rfl,by omega⟩)
  rw [edges hg ht hv h] at hz
  simp only [List.mem_cons,List.mem_append,List.not_mem_nil,or_false] at hz
  have ha := mem_Icc.mp hz'
  rcases hz with rfl|hz|rfl
  · simp at ha; omega
  · exact ⟨_,hz,hz'⟩
  · simp at ha; omega

theorem cells_work (hg : 1 ≤ g) (ht : g+1 < t) (hv : r.Valid) (h : Interior g R r) :
    (beginReplay g R ∅ r.src).work = .ob 0 0 [] ::
      ((cells g R r).map (fun z => Item.wd (freeWord R r.src z)) ++ [.ob t t []]) := by
  change (spans g t (support R r.src ∪ guards t)).map (item R r.src (guards t)) = _
  rw [edges hg ht hv h,List.map_cons,List.map_append,List.map_singleton]
  have hmap : (cells g R r).map (item R r.src (guards t)) =
      (cells g R r).map (fun z => Item.wd (freeWord R r.src z)) :=
    List.map_congr_left fun z hz => if_pos (cells_free hg ht hv h z hz).2
  rw [hmap]
  simp [item,guards]


/-- W2 supplies absolute positions. The tape also recovers the original
support data, including which copies were centered. -/
theorem index_of_tape (L : Plan d) (p : Par) (x : Instc d)
    (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (ht : L.block.g+1 < x.t)
    {i j : Index d x.t} (hi : i ∈ indices L p x ∅) (hj : j ∈ indices L p x ∅)
    (hv : Interior L.block.g p.R i.1) (hw : Interior L.block.g p.R j.1)
    (he : (replayAt L p x ∅ i).work = (replayAt L p x ∅ j).work)
    (hc : tape L.block.g p.R i.1 = tape L.block.g p.R j.1) :
    i = j := by
  have vi := (path_of_index L p x hi).1
  have vj := (path_of_index L p x hj).1
  have hg' : 1 ≤ L.block.g := by omega
  obtain ⟨hs,ha⟩ := read_many hr hg' vi vj (cells_free hg' ht vi hv)
    (cells_free hg' ht vj hw) hc
  have hs' : (start L p x ∅ i.1.src).work.map Item.shape =
      (start L p x ∅ j.1.src).work.map Item.shape := by
    unfold start
    rw [cells_work hg' ht vi hv,cells_work hg' ht vj hw]
    simp only [List.map_cons,List.map_append,List.map_map,Function.comp_def,hs]
  obtain ⟨heq,hp⟩ := path_by_shapes L p x hr hg hi hj hs' he
  unfold start at heq
  rw [cells_work hg' ht vi hv,cells_work hg' ht vj hw] at heq
  have hl := congrArg (List.map Item.lo) (List.append_cancel_right (List.cons.inj heq).2)
  have h₀ : 0 ∉ support p.R i.1.src := fun h => (Nat.not_lt_zero _ (hv _ h).1)
  have h₁ : 0 ∉ support p.R j.1.src := fun h => (Nat.not_lt_zero _ (hw _ h).1)
  exact Prod.ext (recipe_of_charges hr vi vj h₀ h₁ (cells_cover hg' ht vi hv)
    (cells_cover hg' ht vj hw) (ha (by simp only [List.map_map] at hl; exact hl))) hp

/-! A weighted count avoids spending a factor g on an isolated degree-one word. -/

def gapPrice (g : ℕ) : ℝ := g + 3

def letterWeight {g d : ℕ} (u : Step d g) : ℝ :=
  Sum.elim (fun _ => 1) (fun _ => (gapPrice g)⁻¹) u.2

theorem gapPrice_one : 1 ≤ gapPrice g := by unfold gapPrice; linarith [Nat.cast_nonneg (α:=ℝ) g]

theorem letterWeight_nonneg (u : Step d g) : 0 ≤ letterWeight u := by
  rcases u with ⟨a,b|b⟩ <;> simp [letterWeight,gapPrice]
  positivity

private theorem encode_price (g e : ℕ) (a : Tag d) (u : Located d) (us : List (Located d)) :
    (encode g e a u us).length = us.length + 1 ∧
    ((encode g e a u us).map letterWeight).prod = ((gapPrice g)⁻¹)^us.length := by
  induction us generalizing u with
  | nil => simp [encode,letterWeight]
  | cons v vs ih =>
    rw [encode,List.length_cons,List.map_cons,List.prod_cons,(ih v).1,(ih v).2]
    simp [letterWeight,pow_succ']

theorem local_price (hr : 1 ≤ R) (hg : 1 ≤ g) (hv : r.Valid) (hz : Free g R r z) :
    (localCode g R r z).length = (freeWord R r.src z).deg ∧
    1 ≤ (localCode g R r z).length ∧
    ((localCode g R r z).map letterWeight).prod =
      ((gapPrice g)⁻¹)^((localCode g R r z).length-1) := by
  obtain ⟨u,us,hu,_⟩ := charges_dense hr hg hv hz
  rw [← charges_length]
  unfold localCode
  rw [hu]
  have hh := encode_price g z.2 (tagOf (freeWord R r.src z)) u us
  simp only [hh.1,hh.2,List.length_cons,Nat.add_sub_cancel,le_add_iff_nonneg_left,
    zero_le,and_self]

private theorem many_price (hr : 1 ≤ R) (hg : 1 ≤ g) (hv : r.Valid)
    (hz : ∀ z ∈ Z, Free g R r z) :
    let T := Z.flatMap (localCode g R r)
    T.length = (Z.map fun z => (freeWord R r.src z).deg).sum ∧ Z.length ≤ T.length ∧
      (T.map letterWeight).prod = ((gapPrice g)⁻¹)^(T.length-Z.length) := by
  induction Z with
  | nil => simp
  | cons z zs ih =>
    obtain ⟨hl,hn,hp⟩ := local_price hr hg hv (hz z List.mem_cons_self)
    obtain ⟨hl',hn',hp'⟩ := ih (fun _ h => hz _ (List.mem_cons_of_mem _ h))
    dsimp only
    rw [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,List.length_cons,
      List.map_append,List.prod_append,hp,hp',← pow_add]
    exact ⟨by omega,by omega,congrArg _ (by omega)⟩

theorem tape_price (hr : 1 ≤ R) (hg : 1 ≤ g) (ht : g+1 < t)
    (hv : r.Valid) (h : Interior g R r) :
    let W := words (beginReplay g R ∅ r.src).work
    (tape g R r).length = (W.map fun w => w.deg).sum ∧ W.length ≤ (tape g R r).length ∧
    ((tape g R r).map letterWeight).prod = ((gapPrice g)⁻¹)^((tape g R r).length-W.length) := by
  rw [cells_work hg ht hv h]
  simpa [words,List.filterMap_map,Function.comp_def,tape] using
    many_price hr hg hv (cells_free hg ht hv h)


theorem letter_card (hd : 2 ≤ d) : Fintype.card (Letter d) ≤ 15*2^d := by
  have h : 4*(d-1) ≤ 2^d := by
    induction d,hd using Nat.le_induction with
    | base => decide
    | succ d hd ih =>
      rw [pow_succ]
      omega
  have he := pow_succ 2 (d-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ d)] at he
  simp only [Letter,BitLetter,ArmLetter,Ends,Fintype.card_sum,Fintype.card_prod,
    Fintype.card_option,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool]
  omega

def recipeBase (d : ℕ) : ℝ := 15 * (4 * (d:ℝ) + 1) * 2^d

theorem letter_sum (hd : 2 ≤ d) :
    (∑ u : Step d g, letterWeight u) ≤ recipeBase d := by
  have ha : Fintype.card (Bool × Tag d) = 4*d := by
    simp only [Tag,Fintype.card_prod,Fintype.card_option,Fintype.card_fin,Fintype.card_bool]
    omega
  have hb : (Fintype.card (Letter d) : ℝ) ≤ 15 * 2^d := by exact_mod_cast letter_card hd
  have hc : ((g+3:ℕ):ℝ)*(gapPrice g)⁻¹ = 1 := by
    simp only [gapPrice,Nat.cast_add,Nat.cast_ofNat]
    exact mul_inv_cancel₀ (by positivity)
  simp only [Step,Fintype.sum_prod_type,Fintype.sum_sum_type,letterWeight,Sum.elim_inl,
    Sum.elim_inr,Finset.sum_const,card_univ,nsmul_eq_mul,mul_one,ha,Fintype.card_fin,hc]
  push_cast
  unfold recipeBase
  have he := mul_le_mul_of_nonneg_right hb (show (0:ℝ) ≤ 4*d+1 by positivity)
  exact he.trans_eq (by ring)

theorem tape_bound {k : ℕ} (hd : 2 ≤ d) (T : Finset (List (Step d g)))
    (ht : ∀ a ∈ T, a.length = k) :
    (∑ a ∈ T, (a.map letterWeight).prod) ≤ recipeBase d ^ k := by
  classical
  let S := (univ : Finset (Fin k → Step d g)).image List.ofFn
  have hs : T ⊆ S := by
    intro a ha
    have h := ht a ha
    unfold S
    rw [← h]
    exact mem_image.mpr ⟨fun i => a[i.val],mem_univ _,List.ofFn_getElem⟩
  calc
    _ ≤ ∑ a ∈ S, (a.map letterWeight).prod := by
      refine sum_le_sum_of_subset_of_nonneg hs ?_
      intro a _ _
      exact List.prod_nonneg (fun b hb => by
        obtain ⟨u,_,rfl⟩ := List.mem_map.mp hb
        exact letterWeight_nonneg u)
    _ = ∑ a : Fin k → Step d g, ∏ i, letterWeight (a i) := by
      unfold S
      rw [sum_image (fun _ _ _ _ h => List.ofFn_injective h)]
      simp [List.map_ofFn,Fin.prod_ofFn,Function.comp_def]
    _ = (∑ u : Step d g, letterWeight u)^k := by
      rw [← Fintype.prod_sum (fun (_ : Fin k) (u : Step d g) => letterWeight u)]
      simp
    _ ≤ _ := pow_le_pow_left₀ (sum_nonneg fun u _ => letterWeight_nonneg u) (letter_sum hd) _


/-- Cardinal form allowing any indexing of the raw terms. The possible
internal gaps cost only one factor per unit of excess degree. -/
theorem count_tapes {α : Type*} {k M : ℕ} (hd : 2 ≤ d) (hr : 1 ≤ R)
    (hg : 1 ≤ g) (ht : g+1 < t) (A : Finset α) (f : α → Recipe d t)
    (hv : ∀ a ∈ A, (f a).Valid) (h : ∀ a ∈ A, Interior g R (f a))
    (hk : ∀ a ∈ A, ((words (beginReplay g R ∅ (f a).src).work).map fun w => w.deg).sum = k)
    (hn : ∀ a ∈ A, M ≤ (words (beginReplay g R ∅ (f a).src).work).length)
    (hi : Set.InjOn (fun a => tape g R (f a)) (A : Set α)) :
    (A.card : ℝ) ≤ recipeBase d ^ k * gapPrice g ^ (k-M) := by
  classical
  let T := fun a => tape g R (f a)
  have hlen (a) (ha : a ∈ A) : (T a).length = k :=
    (tape_price hr hg ht (hv a ha) (h a ha)).1.trans (hk a ha)
  have hg' : 0 < gapPrice g := zero_lt_one.trans_le gapPrice_one
  rw [← div_le_iff₀ (pow_pos hg' _),div_eq_mul_inv,←inv_pow]
  calc
    _ = ∑ _a ∈ A, ((gapPrice g)⁻¹)^(k-M) := by simp
    _ ≤ ∑ a ∈ A, ((T a).map letterWeight).prod := by
      refine sum_le_sum fun a ha => ?_
      have he := (tape_price hr hg ht (hv a ha) (h a ha)).2.2
      unfold T
      rw [he,show (tape g R (f a)).length = k from hlen a ha]
      exact pow_le_pow_of_le_one (inv_nonneg.mpr hg'.le)
        (inv_le_one_of_one_le₀ gapPrice_one) (Nat.sub_le_sub_left (hn a ha) _)
    _ = ∑ u ∈ A.image T, (u.map letterWeight).prod := by rw [sum_image (show Set.InjOn T (A : Set α) from hi)]
    _ ≤ _ := tape_bound hd _ fun u hu => by
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hu
      exact hlen a ha

theorem count_routes (L : Plan d) (p : Par) (x : Instc d)
    (hd : 2 ≤ d) (hr : 1 ≤ p.R) (hg : 2 ≤ L.block.g) (ht : L.block.g+1 < x.t)
    {k M : ℕ} (A : Finset (Index d x.t))
    (ha : ∀ i ∈ A, i ∈ indices L p x ∅) (hv : ∀ i ∈ A, Interior L.block.g p.R i.1)
    (hk : ∀ i ∈ A, ((words (start L p x ∅ i.1.src).work).map fun w => w.deg).sum = k)
    (hn : ∀ i ∈ A, M ≤ (words (start L p x ∅ i.1.src).work).length)
    (he : ∀ i ∈ A, ∀ j ∈ A, (replayAt L p x ∅ i).work = (replayAt L p x ∅ j).work) :
    (A.card : ℝ) ≤ recipeBase d ^ k * gapPrice L.block.g ^ (k-M) :=
  count_tapes hd hr (by omega : 1 ≤ L.block.g) ht A Prod.fst
    (fun i h => (path_of_index L p x (ha i h)).1) hv hk hn
    (fun i hi j hj => index_of_tape L p x hr hg ht (ha i hi) (ha j hj)
      (hv i hi) (hv j hj) (he i hi j hj))

end CritFPTAS.CA1V2J.P12.altCodex
end
