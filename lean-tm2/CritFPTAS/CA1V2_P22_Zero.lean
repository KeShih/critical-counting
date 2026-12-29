import CritFPTAS.CA1V2_P22_Groups

/-!
# CA-1 v2, P22. Correction-only groups

A correct group in grade zero determines a partition of the physical
signs alone. The all-default group is counted once, with coefficient
one. No nonempty group of grade zero survives with no negative signs.
-/
noncomputable section
namespace CritFPTAS.CA1V2J.P22.RecordSum
open Finset AH AH.N ReadoutAsm CA2 SC.Phi D7 D11 Trace Dictionary Components
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

variable {d m : ℕ} (Q : Quadrature d m) (L : Plan d) (p : Par) (x : Instc d)
  (w : Word d x.t) (ρ : Fin x.t → Fin m) (u : Base L p x)

private theorem has_default (r : List (Weight L p x))
    (hr : r ∈ table Q L p x w ρ u (List.finRange x.t).reverse) :
    ∃ s, r = zeroChoice :: s ∧ ∀ a ∈ s, a.origins ≠ [] := by
  obtain ⟨j,_,hr⟩ := List.mem_flatMap.mp hr
  obtain ⟨b,_,hr⟩ := List.mem_flatMap.mp hr
  unfold rows at hr
  split at hr
  · contradiction
  obtain rfl := List.mem_singleton.mp hr
  unfold reports
  split
  · refine ⟨_,rfl,?_⟩
    intro a ha
    obtain ⟨s,_,ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp ha
    exact List.cons_ne_nil _ _
  · exact ⟨[],rfl,by simp⟩

private theorem empty_product (rs : List (List (Weight L p x)))
    (h : ∀ r ∈ rs, ∃ s, r = zeroChoice :: s ∧ ∀ a ∈ s, a.origins ≠ []) :
    (((D4.product rs).map fun l => l.flatMap Weight.origins).filter List.isEmpty) = [[]] := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨s,rfl,hs⟩ := h r List.mem_cons_self
    have hnil :
        ((s.flatMap fun a => (D4.product rs).map (List.cons a)).map fun l =>
          l.flatMap Weight.origins).filter List.isEmpty = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro l hl
      obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hl
      obtain ⟨a,ha,ht⟩ := List.mem_flatMap.mp ht
      obtain ⟨t,_,rfl⟩ := List.mem_map.mp ht
      simp [hs a ha]
    rw [D4.product,List.flatMap_cons,List.map_append,List.filter_append,hnil,List.append_nil]
    simpa only [List.map_map,Function.comp_def,List.flatMap_cons,zeroChoice,List.nil_append]
      using ih (fun r hr => h r (List.mem_cons_of_mem _ hr))

theorem empty_group :
    (groups Q L p x w ρ u).filter List.isEmpty = [[]] :=
  empty_product L p x _ (has_default Q L p x w ρ u)

theorem cost_zero (ls : List (Origin L p x)) (hc : cost L p x ls = 0)
    (a : Origin L p x) (ha : a ∈ ls) : D8.zGrade a.2.2.parts = 0 := by
  induction ls with
  | nil => contradiction
  | cons b ls ih =>
    rw [cost,List.map_cons,List.sum_cons,Nat.add_eq_zero_iff] at hc
    rcases List.mem_cons.mp ha with rfl|ha
    · exact hc.1
    · exact ih hc.2 ha

def stamp (a : Origin L p x) :=
  issuer x a.2.1 (D11.required L p x a.2.1 a.2.2.parts a.2.2.neg)

theorem issued (hg : 1 ≤ L.block.g) {a : Origin L p x} (ha : Presented L p x w a) :
    D6.vertex x w (stamp L p x a) ∈ marks L p x a.2.1 a.2.2 := by
  classical
  obtain ⟨hv,_,_,b,s,_,_,hm⟩ := ha
  have hi := (of_decide_eq_true (List.mem_filter.mp hm).2).1
  rw [stamp,hi]
  exact issuer_mark L p x a.2.1 hg hv _ _ _ hm

theorem distinct_issuers (hg : 1 ≤ L.block.g) (hw : x.P.live w)
    (ls : List (Origin L p x)) (hl : ls ∈ groups Q L p x w ρ u)
    (hs : (ids L p x ls).Nodup) : (ls.map (stamp L p x)).Nodup := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
  have h := separate_marks L p x ls hs
  have hi (a : Origin L p x) (ha : a ∈ ls) :=
    issued L p x w hg (group_presented Q L p x w ρ u hw ls hl a ha)
  clear hl hs
  induction ls with
  | nil => exact .nil
  | cons a l ih =>
    obtain ⟨hd,h⟩ := List.pairwise_cons.mp h
    refine List.pairwise_cons.mpr ⟨?_,ih h (fun b hb => hi b (List.mem_cons_of_mem _ hb))⟩
    intro b hb he
    have hz := hi a List.mem_cons_self
    change stamp L p x a = stamp L p x b at he
    rw [he] at hz
    exact disjoint_left.mp (hd b hb) hz (hi b (List.mem_cons_of_mem _ hb))

section Plan

def EmptyLaw : Prop :=
  ∀ v : Word d x.t, x.P.live v → (recorded L p x v).filter List.isEmpty = [[]] ∧
    ∀ c ∈ recorded L p x v, D8.zGrade c = 0 → c = []

theorem emptyLaw_plan (hd : 2 ≤ d) (Q : Quadrature d m) (ε : ℝ) (h : 0 < ε) (p : Par)
    (x : Instc d) (hx : OK (plan hd Q ε h).K ε p x) : EmptyLaw (plan hd Q ε h) p x :=
  fun v hv => ⟨empty_once hd Q ε h p x v hx hv,zero_empty hd Q ε h p x v hx hv⟩

def block (a : Origin L p x) : Block L p x [] := (∅,a.2.2.neg)

theorem zero_data (hx : EmptyLaw L p x) (hw : x.P.live w)
    (T : D11.Signs L p x) (ht : T ⊆ chosen L p x w univ)
    (hd' : (T : Set (SignAddr L p x)).Pairwise
      (fun i j => Disjoint (D11.pad x w i.val) (D11.pad x w j.val)))
    (ls : List (Origin L p x)) (hl : ls ∈ groups Q L p x w ρ u)
    (hc : correct L p x w T ls) (hz : cost L p x ls = 0)
    (a : Origin L p x) (ha : a ∈ ls) :
    a.2.2.parts = [] ∧ a.2.2.neg ∈ affordable L p x w [] ∧
    connected (footprints L p x w [] a.2.2.neg) ∧
    marks L p x a.2.1 a.2.2 = marks L p x w (sub L p x [] (block L p x a)) := by
  obtain ⟨hv,hr,hag,_⟩ := group_presented Q L p x w ρ u hw ls hl a ha
  obtain ⟨hp,_,hconn⟩ := Contour.record_data p x L a.2.1 a.2.2 hr
  have he := (hx a.2.1 hv).2 _ hp (cost_zero L p x ls hz a ha)
  have hsub := neg_sub L p x w hc ha
  have hval := hc.2.2 a ha
  have hrange := Subset.trans hsub ht
  have hcor := transfer_corrections L p x w a.2.1 hw hv a.2.2 hr he hag hval hrange
    (hd'.mono (coe_subset.mpr hsub))
  have hfp := transfer_footprints L p x w a.2.1 hw hv a.2.2 hr hag hval hrange
    (Subset.refl a.2.2.neg)
  rw [he,hfp] at hconn
  refine ⟨he,hcor,hconn,?_⟩
  rw [marks,he,hfp]
  rfl

def blocks (ls : List (Origin L p x)) :=
  (ls.map (block L p x)).toFinset

theorem zero_partition (hx : EmptyLaw L p x) (hg : 1 ≤ L.block.g) (hw : x.P.live w)
    (T : D11.Signs L p x) (ht : T ⊆ chosen L p x w univ) (htc : signCost L p x T ≤ H p x)
    (hd' : (T : Set (SignAddr L p x)).Pairwise
      (fun i j => Disjoint (D11.pad x w i.val) (D11.pad x w j.val)))
    (ls : List (Origin L p x)) (hl : ls ∈ groups Q L p x w ρ u)
    (hc : correct L p x w T ls) (hz : cost L p x ls = 0) :
    T ∈ affordable L p x w [] ∧ Partition L p x w [] T (blocks L p x ls) := by
  classical
  have hm := zero_data Q L p x w ρ u hx hw T ht hd' ls hl hc hz
  have hs : T ∈ subsets L p x w [] := by
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,htc,hd'⟩
    intro z hz
    rw [← hc.2.1] at hz
    obtain ⟨a,ha,hz⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hz)
    exact mem_powerset.mp (mem_filter.mp (mem_filter.mp (hm a ha).2.1).1).1
      (mem_toList.mp hz)
  have hem : [] ∈ recorded L p x w := by
    have h' : [] ∈ (recorded L p x w).filter List.isEmpty := by
      rw [(hx w hw).1]
      exact List.mem_singleton_self _
    exact (List.mem_filter.mp h').1
  refine ⟨mem_filter.mpr ⟨hs,by simpa [D8.zGrade] using htc⟩,
    partition_of_marks L p x w [] T hg hw hem hs _ ?_ ?_ ?_ ?_⟩
  · ext i
    exact Fin.elim0 i
  · ext z
    rw [← hc.2.1]
    simp [blocks,block,negatives]
  · intro A ha
    obtain ⟨a,ha',rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    exact (hm a ha').2.2.1
  · intro A ha B hb hne
    obtain ⟨a,ha',rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp ha)
    obtain ⟨b,hb',rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hb)
    rw [← (hm a ha').2.2.2,← (hm b hb').2.2.2]
    let _ : Std.Symm (fun a b : Origin L p x =>
        Disjoint (marks L p x a.2.1 a.2.2) (marks L p x b.2.1 b.2.2)) :=
      ⟨fun _ _ hh => hh.symm⟩
    exact (separate_marks L p x ls hc.1).forall ha' hb' fun e => hne (congrArg (block L p x) e)

private theorem discard_nonempty {A : Type} (ls : List (List A))
    (f : List A → RPol) (he : ls.filter List.isEmpty = [[]])
    (hf : ∀ l ∈ ls, l ≠ [] → f l ∈ rd5i_I 0) :
    (ls.map f).sum - f [] ∈ rd5i_I 0 := by
  have aux (xs : List (List A)) (h : ∀ l ∈ xs, l ≠ [] → f l ∈ rd5i_I 0) :
      (xs.map f).sum - ((xs.filter List.isEmpty).map f).sum ∈ rd5i_I 0 := by
    induction xs with
    | nil => simp
    | cons a xs ih =>
      have hi := ih (fun b hb => h b (List.mem_cons_of_mem _ hb))
      cases a with
      | nil => simpa [List.filter_cons] using hi
      | cons b l =>
        simpa [List.filter_cons,← add_sub_assoc] using
          add_mem (h _ List.mem_cons_self (List.cons_ne_nil _ _)) hi
  simpa [he] using aux ls hf

theorem expected_zero (hx : EmptyLaw L p x) (hw : x.P.live w)
    (T : D11.Signs L p x) :
    AH.setE1 (expected Q L p x w ρ u T) -
      (if T ∈ affordable L p x w [] then 1 else 0) ∈ rd5i_I 0 := by
  classical
  have hm : expected Q L p x w ρ u T - recordAt Q L p x w ρ u [] T ∈ rd5i_I 0 := by
    apply discard_nonempty (recorded L p x w) (fun c => recordAt Q L p x w ρ u c T)
      ((hx w hw).1)
    intro c hc he
    rw [recordAt]
    split
    · apply rd5i_mem_I.mpr
      intro ν hν
      rw [parts_grade Q L p x w ρ u.fixed c ν hν]
      exact Nat.one_le_iff_ne_zero.mpr fun hz => he ((hx w hw).2 c hc hz)
    · exact zero_mem _
  simpa [map_sub,recordAt,piece,apply_ite] using rd5i_setE1_mem_I hm

theorem retained_empty (hx : EmptyLaw L p x) (hw : x.P.live w) :
    retained Q L p x w ρ u ∅ - 1 ∈ rd5i_I 0 := by
  classical
  have hnil : clipped Q L p x w ρ u ∅ [] = 1 := by
    simp [clipped,cost,signCost,sumAt,correct,ids,negatives]
  rw [← hnil]
  apply discard_nonempty _ _ (empty_group Q L p x w ρ u)
  intro ls hl hne
  rw [clipped]
  split
  · rw [sumAt]
    split
    · rename_i hc
      apply rd5i_setE1_mem_I
      apply rd5i_mem_I.mpr
      intro ν hν
      rw [group_grade Q L p x w ρ u ls ν hν]
      apply Nat.one_le_iff_ne_zero.mpr
      intro hz
      obtain ⟨a,ha⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨hv,hr,_⟩ := group_presented Q L p x w ρ u hw ls hl a ha
      obtain ⟨hp,_,hconn⟩ := Contour.record_data p x L a.2.1 a.2.2 hr
      have he := (hx a.2.1 hv).2 _ hp (cost_zero L p x ls hz a ha)
      have hn := subset_empty.mp (neg_sub L p x w hc ha)
      have hh := hconn.1
      simp [he,hn,footprints] at hh
    · exact zero_mem _
  · exact zero_mem _

theorem placement_empty (hx : EmptyLaw L p x) (hw : x.P.live w) :
    retained Q L p x w ρ u ∅ - AH.setE1 (expected Q L p x w ρ u ∅) ∈ rd5i_I 0 := by
  have ht : ∅ ∈ affordable L p x w [] := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),?_,?_⟩,?_⟩
    · simp [signCost]
    · simp
    · simp [signCost,D8.zGrade]
  have he := expected_zero Q L p x w ρ u hx hw ∅
  rw [if_pos ht] at he
  simpa only [sub_sub_sub_cancel_right] using sub_mem (retained_empty Q L p x w ρ u hx hw) he

end Plan
end CritFPTAS.CA1V2J.P22.RecordSum
end
